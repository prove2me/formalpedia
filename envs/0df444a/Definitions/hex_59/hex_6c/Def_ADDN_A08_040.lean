-- Prove2me | Definitions.hex_59.hex_6c.Def_ADDN_A08_040
-- name    : ADDN_A08_040
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:58:54.513974+00:00
-- url     : https://prove2.me/theorems/596c5a00-e2fd-53a8-9ac1-0d267c5f35d0
-- title:
--   ADDN library part A08_040
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackVistaRawFinish`, `Counting.StackDagCanonicalCollectStep`, `Counting.StackDagCanonicalCollectLoop`, `Counting.StackDagCanonicalCollectHeader`, `Counting.StackDagCanonicalCollectBounds`, `Counting.StackDagCanonicalCollectEncoding`, `Counting.StackDagCanonicalCommit`, `Counting.StackDagCanonicalRead`, `Counting.StackDagCanonicalCommitLoopStep`, `Counting.StackDagCanonicalCommitLoopBody`, `Counting.DagCanonicalCollectSpec` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A07_025`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_59.hex_9e.Def_ADDN_A07_025
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def internVista (pool : Array Executable.Node) (node : Executable.Node) : Executable.Vista :=
  let result := Executable.intern pool node
  ⟨result.1,result.2⟩
def finish : Routine 94 := sequence (move 93 64 0 69)
  (sequence Import.internNode (sequence (clear 0) (sequence (clear 1)
    (sequence (frameRoutine 93 3 1 4) (sequence (move 93 2 1 4) (clear 71))))))
def finishBudget (pool : Array Executable.Node) (node : Executable.Node) : Nat :=
  let P := ((Encoding.array Encoding.node).encode pool).length
  let Q := (Encoding.node.encode node).length
  let result := Executable.intern pool node
  8000*(P+Q+1)^4+7*P+Q+5*result.2.bits.length+
    6*((Encoding.array Encoding.node).encode result.1).length+22
def finishedStore (store : Store 94) (pool : Array Executable.Node) (node : Executable.Node) : Store 94 :=
  Function.update (Function.update (Function.update store 64 []) 71 [])
    1 (Encoding.vista.encode (internVista pool node))
theorem finish_executes (store : Store 94) (pool : Array Executable.Node) (node : Executable.Node)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (nodeAt : store 1=Encoding.node.encode node) (flag : store 71=[true])
    (empty : ∀ r:Fin 96,r=0 ∨ (2≤ r.val ∧ r.val≤37) ∨ r=69 → store r=[]) :
    ∃ time ≤ finishBudget pool node,
      Executes finish store time (finishedStore store pool node) := by
  let P := (Encoding.array Encoding.node).encode pool
  let Q := Encoding.node.encode node
  let result := Executable.intern pool node
  let R := (Encoding.array Encoding.node).encode result.1
  have moving := move_executes 93 (64:Fin 96) 0 69 (by decide) (by decide) (by decide)
    store (empty 69 (by simp))
  rw [poolAt,empty 0 (by simp),List.append_nil] at moving
  let a := Function.update (Function.update store 0 P) 64 []
  obtain ⟨ti,bi,ri⟩ := Import.internNode_executes a pool node
    (by simp [a,P]) (by simp [a,nodeAt]) (by
      intro r lo hi
      have n0:r≠0 := by intro eq;subst r;norm_num at lo
      have n64:r≠64 := by intro eq;subst r;norm_num at hi
      simp [a,n0,n64,empty r (Or.inr (Or.inl ⟨lo,hi⟩))])
  let b := Function.update (Function.update a 2 R) 3 result.2.bits
  have clearP := clear_executes (0:Fin 96) b
  rw [show b 0=P by simp [b,a]] at clearP
  let c := Function.update b 0 []
  have clearQ := clear_executes (1:Fin 96) c
  rw [show c 1=Q by simp [c,b,a,Q,nodeAt]] at clearQ
  let d := Function.update c 1 []
  have framed := frame_executes 93 (3:Fin 96) 1 4 (by decide) (by decide) (by decide)
    d (by simp [d,c,b,a,empty])
  rw [show d 3=result.2.bits by simp [d,c,b]] at framed
  let e := Function.update (Function.update d 3 []) 1 (Encoding.natural.encode result.2)
  have framedEq : frameResult 93 (3:Fin 96) 1 4 d=e := by
    funext r
    by_cases n1:r=1 <;> by_cases n3:r=3 <;> by_cases n4:r=4 <;>
      simp [frameResult,e,d,c,b,a,Encoding.natural,n1,n3,n4,empty]
  rw [framedEq] at framed
  have output := move_executes 93 (2:Fin 96) 1 4 (by decide) (by decide) (by decide)
    e (by simp [e,d,c,b,a,empty])
  rw [show e 2=R by simp [e,d,c,b],show e 1=Encoding.natural.encode result.2 by simp [e]] at output
  let f := Function.update (Function.update e 1 (R++Encoding.natural.encode result.2)) 2 []
  have clearing := clear_executes (71:Fin 96) f
  rw [show f 71=[true] by simp [f,e,d,c,b,a,flag],List.length_singleton] at clearing
  have final : Function.update f 71 []=finishedStore store pool node := by
    funext r
    by_cases n0:r=0 <;> by_cases n1:r=1 <;> by_cases n2:r=2 <;> by_cases n3:r=3 <;>
      by_cases n64:r=64 <;> by_cases n71:r=71 <;>
      simp [finishedStore,internVista,Encoding.vista,Encoding.transport,Encoding.product,Encoding.array,
        f,e,d,c,b,a,R,result,n0,n1,n2,n3,n64,n71,empty]
  rw [final] at clearing
  refine ⟨_,?_,moving.sequence (ri.sequence (clearP.sequence (clearQ.sequence
    (framed.sequence (output.sequence clearing)))))⟩
  have inputP : a 0=P := by simp [a]
  have inputQ : a 1=Q := by simp [a,Q,nodeAt]
  rw [inputP,inputQ] at bi
  dsimp only [finishBudget]
  dsimp only [P,Q,R,result] at *
  omega
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def CollectScratch (store : Store 94) : Prop :=
  ∀ r : Fin 96, 2 ≤ r.val → r.val ≤ 79 → r ≠ 64 → store r=[]
def collectStep : Routine 94 := sequence Import.mapNode
  (sequence collectLevel (sequence chooseRecord (pushBit 83 true)))
def collectStepResult (store : Store 94) (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool) (index level : Nat) : Store 94 :=
  let base := Function.update (Function.update store 0 suffix) 83 (List.replicate (index+1) true)
  if node.level=level then
    Function.update (Function.update base 85
      (Sort.recordCodec.encode (index,Executable.referenceMap mapping node)++store 85)) 86 (true::store 86)
  else base
def collectStepBudget (store : Store 94) (mapping : Array Nat) (node : Executable.Node)
    (index level : Nat) : Nat :=
  30000000000*((store 0).length+(store 1).length+1)^7+
  30*((Encoding.node.encode (Executable.referenceMap mapping node)).length+level.bits.length+1)+
  101*(index+(Encoding.node.encode (Executable.referenceMap mapping node)).length+1)^2+4
theorem collectStep_executes (store : Store 94) (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool) (index level : Nat)
    (source : store 0=Encoding.node.encode node++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (indexAt : store 83=List.replicate index true) (levelAt : store 82=level.bits)
    (empty : CollectScratch store) :
    ∃ time ≤ collectStepBudget store mapping node index level,
      Executes collectStep store time (collectStepResult store mapping node suffix index level) := by
  let target := Executable.referenceMap mapping node
  let a := Function.update (Function.update store 0 suffix) 3 (Encoding.node.encode target)
  obtain ⟨t0,b0,r0⟩ := Import.mapNode_executes store mapping node suffix source mappingAt
    (fun r lower upper=>empty r lower (by omega) (by intro eq;subst r;omega))
  obtain ⟨t1,b1,r1⟩ := collectLevel_executes a target level (by simp [a])
    (by simp [a,levelAt]) (by
      intro r eligible
      have lo : 2 ≤ r.val := by rcases eligible with rfl|bounds <;> simp_all; omega
      have hi : r.val ≤ 79 := by rcases eligible with rfl|bounds <;> simp_all;omega
      have n0 : r ≠ 0 := by intro eq;subst r;omega
      have n3 : r ≠ 3 := by rcases eligible with rfl|bounds <;> simp_all;intro eq;subst r;omega
      have n64 : r ≠ 64 := by rcases eligible with rfl|bounds <;> simp_all;intro eq;subst r;omega
      simp [a,n0,n3,empty r lo hi n64])
  let b := Function.update a 67 [decide (target.level=level)]
  obtain ⟨t2,b2,r2⟩ := chooseRecord_executes b index target (decide (target.level=level))
    (by simp [b,a]) (by simp [b,a,indexAt]) (by simp [b])
    (by simp [b,a,empty 2 (by decide) (by decide) (by decide)])
    (by simp [b,a,empty 4 (by decide) (by decide) (by decide)])
    (by simp [b,a,empty 5 (by decide) (by decide) (by decide)])
  let c := chosenRecordStore b index target (decide (target.level=level))
  have push := pushBit_executes (83:Fin 96) true c
  have final : Function.update c 83 (true::c 83)=collectStepResult store mapping node suffix index level := by
    have e3 := empty 3 (by decide) (by decide) (by decide)
    have e67 := empty 67 (by decide) (by decide) (by decide)
    have targetLevel : target.level=node.level := rfl
    funext r
    by_cases selected : node.level=level
    · by_cases r0 : r=0 <;> by_cases r3 : r=3 <;> by_cases r67 : r=67 <;>
        by_cases r83 : r=83 <;> by_cases r85 : r=85 <;> by_cases r86 : r=86 <;>
        simp [c,chosenRecordStore,selectedRecordStore,b,a,collectStepResult,
          targetLevel,selected,r0,r3,r67,r83,r85,r86,e3,e67,indexAt,List.replicate_succ,target]
    · by_cases r0 : r=0 <;> by_cases r3 : r=3 <;> by_cases r67 : r=67 <;>
        by_cases r83 : r=83 <;>
        simp [c,chosenRecordStore,b,a,collectStepResult,
          targetLevel,selected,r0,r3,r67,r83,e3,e67,indexAt,List.replicate_succ]
  rw [final] at push
  refine ⟨_,?_,r0.sequence (r1.sequence (r2.sequence push))⟩
  dsimp only [collectStepBudget]
  have a3 : a 3=Encoding.node.encode target := by simp [a]
  have a82 : a 82=level.bits := by simp [a,levelAt]
  rw [a3,a82] at b1
  dsimp only [target] at b1 b2
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
private theorem sequence_append (first last : List Sort.Record) :
    Encoding.sequence Sort.recordCodec (first++last)=
      Encoding.sequence Sort.recordCodec first++Encoding.sequence Sort.recordCodec last := by
  induction first with
  | nil => rfl
  | cons value rest ih => simp [Encoding.sequence,ih,List.append_assoc]
private theorem replicate_cons_append (n : Nat) (suffix : List Bool) :
    List.replicate n true++true::suffix=true::(List.replicate n true++suffix) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (true::·) ih
def collectEntries (mapping : Array Nat) (level : Nat) : Nat → List Executable.Node → List Sort.Record
  | _,[] => []
  | index,node::nodes =>
      let tail := collectEntries mapping level (index+1) nodes
      if node.level=level then (index,Executable.referenceMap mapping node)::tail else tail
abbrev collectLoop : Routine 94 := forEach 84 collectStep
def collectLoopBudget (mapping : Array Nat) (level : Nat) : Nat → List Executable.Node → List Bool → Nat
  | _,[],_ => 1
  | index,node::nodes,suffix =>
      30000000000*((Encoding.sequence Encoding.node (node::nodes)++suffix).length+
        ((Encoding.array Encoding.natural).encode mapping).length+1)^7+
      30*((Encoding.node.encode (Executable.referenceMap mapping node)).length+level.bits.length+1)+
      101*(index+(Encoding.node.encode (Executable.referenceMap mapping node)).length+1)^2+6+
      collectLoopBudget mapping level (index+1) nodes suffix
def collectLoopResult (store : Store 94) (mapping : Array Nat) (nodes : List Executable.Node)
    (suffix : List Bool) (index level : Nat) : Store 94 :=
  let entries := collectEntries mapping level index nodes
  Function.update (Function.update (Function.update (Function.update (Function.update store
    0 suffix) 83 (List.replicate (index+nodes.length) true)) 84 [])
    85 (Encoding.sequence Sort.recordCodec entries.reverse++store 85))
    86 (List.replicate entries.length true++store 86)
theorem collectStepResult_scratch (store : Store 94) (mapping : Array Nat)
    (node : Executable.Node) (suffix : List Bool) (index level : Nat) (empty : CollectScratch store) :
    CollectScratch (collectStepResult store mapping node suffix index level) := by
  intro r lo hi n64
  have n0 : r≠0 := by intro eq;subst r;omega
  have n83 : r≠83 := by intro eq;subst r;omega
  have n85 : r≠85 := by intro eq;subst r;omega
  have n86 : r≠86 := by intro eq;subst r;omega
  simp [collectStepResult,ite_apply,n0,n83,n85,n86,empty r lo hi n64]
theorem collectLoop_executes (store : Store 94) (mapping : Array Nat) (nodes : List Executable.Node)
    (suffix : List Bool) (index level : Nat)
    (source : store 0=Encoding.sequence Encoding.node nodes++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (indexAt : store 83=List.replicate index true) (levelAt : store 82=level.bits)
    (counter : store 84=List.replicate nodes.length true) (empty : CollectScratch store) :
    ∃ time ≤ collectLoopBudget mapping level index nodes suffix,
      Executes collectLoop store time (collectLoopResult store mapping nodes suffix index level) := by
  induction nodes generalizing store index with
  | nil =>
    have counterEmpty : store 84=[] := by simpa using counter
    obtain ⟨run,halt⟩ := repeat_empty (84:Fin 96) collectStep store counterEmpty
    have final : collectLoopResult store mapping [] suffix index level=store := by
      funext r
      by_cases r0 : r=0 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
        by_cases r85 : r=85 <;> by_cases r86 : r=86 <;>
        simp_all [collectLoopResult,collectEntries,Encoding.sequence]
    exact ⟨1,le_rfl,⟨1,store⟩,run,halt,final.symm⟩
  | cons node nodes ih =>
    let consumed := Function.update store 84 (List.replicate nodes.length true)
    have scratch : CollectScratch consumed := by
      intro r lo hi n64
      have n84 : r≠84 := by intro eq;subst r;omega
      simp [consumed,n84,empty r lo hi n64]
    obtain ⟨tb,bb,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ := collectStep_executes consumed mapping node
      (Encoding.sequence Encoding.node nodes++suffix) index level
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,mappingAt]) (by simp [consumed,indexAt]) (by simp [consumed,levelAt]) scratch
    let middle := collectStepResult consumed mapping node (Encoding.sequence Encoding.node nodes++suffix) index level
    obtain ⟨tt,bt,tailFinish,tailRun,tailHalt,tailStore⟩ := ih middle (index+1)
      (by simp [middle,collectStepResult,ite_apply]) (by simp [middle,collectStepResult,ite_apply,consumed,mappingAt])
      (by simp [middle,collectStepResult,ite_apply]) (by simp [middle,collectStepResult,ite_apply,consumed,levelAt])
      (by simp [middle,collectStepResult,ite_apply,consumed])
      (collectStepResult_scratch consumed mapping node _ index level scratch)
    have iteration := repeat_iteration (84:Fin 96) collectStep store true
      (List.replicate nodes.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter)
      tb bodyFinish bodyRun bodyHalt
    have final : collectLoopResult middle mapping nodes suffix (index+1) level=
        collectLoopResult store mapping (node::nodes) suffix index level := by
      funext r
      by_cases selected : node.level=level <;>
        by_cases r0 : r=0 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
        by_cases r85 : r=85 <;> by_cases r86 : r=86 <;>
        simp [collectLoopResult,collectEntries,middle,collectStepResult,consumed,selected,
          r0,r83,r84,r85,r86,List.reverse_cons,sequence_append,Encoding.sequence,
          List.append_assoc,replicate_cons_append,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      all_goals rw [Nat.add_comm 1]; rfl
    refine ⟨tb+2+tt,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · have sourceAt : consumed 0=Encoding.sequence Encoding.node (node::nodes)++suffix := by
        simpa [consumed] using source
      have mapAt : consumed 1=(Encoding.array Encoding.natural).encode mapping := by simp [consumed,mappingAt]
      dsimp only [collectStepBudget] at bb
      rw [sourceAt,mapAt] at bb
      dsimp only [collectLoopBudget]
      omega
    · rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
def collectHeaderRoles : FullListWorkspace 79 :=
  ⟨![0,81,2,3,84,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def collectHeader : Routine 94 := readListHeader 79 collectHeaderRoles
theorem collectHeader_executes (store : Store 94) (nodes : List Executable.Node)
    (source : store 0=(Encoding.list Encoding.node).encode nodes) (status : store 81=[true])
    (empty : CollectScratch store) (counter : store 84=[]) :
    ∃ time ≤ 1820*((store 0).length+1)^3,
      Executes collectHeader store time
        (Function.update (Function.update store 0 (Encoding.sequence Encoding.node nodes))
          84 (List.replicate nodes.length true)) := by
  have ran := readListHeader_canonical 79 collectHeaderRoles store true [] status
    (by
      intro r member
      fin_cases r <;> simp_all [collectHeaderRoles,CollectScratch])
    Encoding.node Encoding.node_positive_length nodes []
    (by simpa [collectHeaderRoles] using source)
  simpa [collectHeader,collectHeaderRoles] using ran
def collectFinishRoles : PowerWorkspace 91 := ⟨![86,85,2,3,4],by decide⟩
def collectFinish : Routine 94 := sequence (emitNatural 91 collectFinishRoles)
  (sequence (clear 83) (clear 86))
theorem collectFinish_executes (store : Store 94) (records : List Sort.Record) (index : Nat)
    (recordsAt : store 85=Encoding.sequence Sort.recordCodec records)
    (countAt : store 86=List.replicate records.length true)
    (indexAt : store 83=List.replicate index true)
    (empty : CollectScratch store) :
    ∃ time ≤ 20*(records.length+1)^2+index+records.length+4,
      Executes collectFinish store time
        (Function.update (Function.update (Function.update store
          85 ((Encoding.list Sort.recordCodec).encode records)) 83 []) 86 []) := by
  obtain ⟨t,b,r⟩ := emitNatural_executes 91 collectFinishRoles store
    (empty 2 (by decide) (by decide) (by decide))
    (empty 3 (by decide) (by decide) (by decide))
    (empty 4 (by decide) (by decide) (by decide))
  change t ≤ 20*((store 86).length+1)^2 at b
  change Executes (emitNatural 91 collectFinishRoles) store t
    (Function.update store 85 (Encoding.natural.encode (store 86).length++store 85)) at r
  rw [countAt,List.length_replicate,recordsAt] at r
  rw [countAt,List.length_replicate] at b
  let a := Function.update store 85 ((Encoding.list Sort.recordCodec).encode records)
  have clearIndex := clear_executes (83:Fin 96) a
  rw [show a 83=List.replicate index true by simp [a,indexAt],List.length_replicate] at clearIndex
  let middle := Function.update a 83 []
  have clearCount := clear_executes (86:Fin 96) middle
  rw [show middle 86=List.replicate records.length true by simp [middle,a,countAt],List.length_replicate] at clearCount
  exact ⟨_,by omega,r.sequence (clearIndex.sequence clearCount)⟩
def collectRecords : Routine 94 := sequence collectHeader (sequence collectLoop collectFinish)
def collectedStore (store : Store 94) (mapping : Array Nat) (nodes : List Executable.Node) (level : Nat) : Store 94 :=
  Function.update (Function.update store 0 []) 85
    ((Encoding.list Sort.recordCodec).encode (collectEntries mapping level 0 nodes).reverse)
theorem collectRecords_executes (store : Store 94) (mapping : Array Nat) (nodes : List Executable.Node)
    (level : Nat) (source : store 0=(Encoding.list Encoding.node).encode nodes)
    (mapAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (levelAt : store 82=level.bits) (status : store 81=[true])
    (index : store 83=[]) (counter : store 84=[]) (records : store 85=[]) (count : store 86=[])
    (empty : CollectScratch store) :
    ∃ time ≤ 1820*((store 0).length+1)^3+1+
      (collectLoopBudget mapping level 0 nodes []+1+
        (20*((collectEntries mapping level 0 nodes).length+1)^2+
          nodes.length+(collectEntries mapping level 0 nodes).length+4)),
      Executes collectRecords store time (collectedStore store mapping nodes level) := by
  obtain ⟨th,bh,rh⟩ := collectHeader_executes store nodes source status empty counter
  let ready := Function.update (Function.update store 0 (Encoding.sequence Encoding.node nodes))
    84 (List.replicate nodes.length true)
  have readyEmpty : CollectScratch ready := by
    intro r lo hi n64
    have n0 : r≠0 := by intro eq;subst r;omega
    have n84 : r≠84 := by intro eq;subst r;omega
    simp [ready,n0,n84,empty r lo hi n64]
  obtain ⟨tl,bl,rl⟩ := collectLoop_executes ready mapping nodes [] 0 level
    (by simp [ready]) (by simp [ready,mapAt]) (by simp [ready,index])
    (by simp [ready,levelAt]) (by simp [ready]) readyEmpty
  let result := collectLoopResult ready mapping nodes [] 0 level
  have resultEmpty : CollectScratch result := by
    intro r lo hi n64
    have n0 : r≠0 := by intro eq;subst r;omega
    have n83 : r≠83 := by intro eq;subst r;omega
    have n84 : r≠84 := by intro eq;subst r;omega
    have n85 : r≠85 := by intro eq;subst r;omega
    have n86 : r≠86 := by intro eq;subst r;omega
    simp [result,collectLoopResult,n0,n83,n84,n85,n86,readyEmpty r lo hi n64]
  obtain ⟨tf,bf,rf⟩ := collectFinish_executes result
    (collectEntries mapping level 0 nodes).reverse nodes.length
    (by simp [result,collectLoopResult,ready,records])
    (by simp [result,collectLoopResult,ready,count])
    (by simp [result,collectLoopResult]) resultEmpty
  have final : Function.update (Function.update (Function.update result
      85 ((Encoding.list Sort.recordCodec).encode (collectEntries mapping level 0 nodes).reverse)) 83 []) 86 []=
      collectedStore store mapping nodes level := by
    funext r
    by_cases r0 : r=0 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;>
      by_cases r85 : r=85 <;> by_cases r86 : r=86 <;>
      simp [result,collectLoopResult,collectedStore,ready,r0,r83,r84,r85,r86,index,counter,count]
  rw [final] at rf
  simp only [List.length_reverse] at bf
  exact ⟨_,by omega,rh.sequence (rl.sequence rf)⟩
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option maxHeartbeats 2000000
private theorem step_cap (mapping : Array Nat) (node : Executable.Node) (source index level cap : Nat)
    (positive : 1 ≤ cap) (sourceBound : source ≤ cap)
    (nodeBound : (Encoding.node.encode node).length ≤ cap)
    (mapBound : ((Encoding.array Encoding.natural).encode mapping).length ≤ cap)
    (indexBound : index ≤ cap) (levelBound : level.bits.length ≤ cap) :
    30000000000*(source+((Encoding.array Encoding.natural).encode mapping).length+1)^7+
      30*((Encoding.node.encode (Executable.referenceMap mapping node)).length+level.bits.length+1)+
      101*(index+(Encoding.node.encode (Executable.referenceMap mapping node)).length+1)^2 ≤
        100000000000000*cap^7 := by
  have remapped := Executable.referenceMap_encoded_polynomial mapping node
  have base : (Encoding.node.encode node).length+((Encoding.array Encoding.natural).encode mapping).length+1 ≤ 3*cap := by omega
  have output : (Encoding.node.encode (Executable.referenceMap mapping node)).length ≤ 45*cap^2 := by
    have p := Nat.pow_le_pow_left base 2
    nlinarith only [remapped,p]
  have linear : cap ≤ cap^2 := Nat.le_self_pow (by decide) _
  have one2 : 1 ≤ cap^2 := one_le_pow₀ positive
  have source : source+((Encoding.array Encoding.natural).encode mapping).length+1 ≤ 3*cap := by omega
  have chosen : index+(Encoding.node.encode (Executable.referenceMap mapping node)).length+1 ≤ 47*cap^2 := by omega
  have p7 := Nat.pow_le_pow_left source 7
  have p2 := Nat.pow_le_pow_left chosen 2
  rw [Nat.mul_pow] at p7 p2
  rw [←Nat.pow_mul] at p2
  norm_num only [Nat.reducePow,Nat.reduceMul] at p7 p2
  have lift2 : cap^2 ≤ cap^7 := Nat.pow_le_pow_right positive (by decide)
  have lift4 : cap^4 ≤ cap^7 := Nat.pow_le_pow_right positive (by decide)
  nlinarith only [p7,p2,output,levelBound,linear,one2,lift2,lift4]
theorem collectLoopBudget_cap (mapping : Array Nat) (level index : Nat)
    (nodes : List Executable.Node) (suffix : List Bool) (cap : Nat)
    (positive : 1 ≤ cap)
    (sourceBound : (Encoding.sequence Encoding.node nodes++suffix).length ≤ cap)
    (mapBound : ((Encoding.array Encoding.natural).encode mapping).length ≤ cap)
    (indexBound : index+nodes.length ≤ cap) (levelBound : level.bits.length ≤ cap) :
    collectLoopBudget mapping level index nodes suffix ≤
      nodes.length*(100000000000000*cap^7+6)+1 := by
  induction nodes generalizing index with
  | nil => simp [collectLoopBudget]
  | cons node nodes ih =>
    have lengths : (Encoding.sequence Encoding.node (node::nodes)++suffix).length=
        (Encoding.node.encode node).length+(Encoding.sequence Encoding.node nodes++suffix).length := by
      simp [Encoding.sequence,List.length_append]
    have nodeBound : (Encoding.node.encode node).length ≤ cap := by omega
    have sourceTail : (Encoding.sequence Encoding.node nodes++suffix).length ≤ cap := by omega
    have nextIndex : index+1+nodes.length ≤ cap := by simp only [List.length_cons] at indexBound;omega
    have first := step_cap mapping node (Encoding.sequence Encoding.node (node::nodes)++suffix).length
      index level cap positive sourceBound nodeBound mapBound (by omega) levelBound
    have last := ih (index+1) sourceTail nextIndex
    simp only [collectLoopBudget,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem collectEntries_length_le (mapping : Array Nat) (level index : Nat) (nodes : List Executable.Node) :
    (collectEntries mapping level index nodes).length ≤ nodes.length := by
  induction nodes generalizing index with
  | nil => rfl
  | cons node nodes ih =>
    have tail := ih (index+1)
    by_cases same : node.level=level <;> simp [collectEntries,same] <;> omega
def collectInputSize (mapping : Array Nat) (nodes : List Executable.Node) (level : Nat) : Nat :=
  ((Encoding.list Encoding.node).encode nodes).length+
    ((Encoding.array Encoding.natural).encode mapping).length+level.bits.length+1
def collectCoefficient : Nat := 100000000002000
theorem collectRecords_polynomial (store : Store 94) (mapping : Array Nat) (nodes : List Executable.Node)
    (level : Nat) (source : store 0=(Encoding.list Encoding.node).encode nodes)
    (mapAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (levelAt : store 82=level.bits) (status : store 81=[true])
    (index : store 83=[]) (counter : store 84=[]) (records : store 85=[]) (count : store 86=[])
    (empty : CollectScratch store) :
    ∃ time ≤ collectCoefficient*((store 0).length+(store 1).length+(store 82).length+1)^8,
      Routine.Executes collectRecords store time (collectedStore store mapping nodes level) := by
  obtain ⟨time,bound,run⟩ := collectRecords_executes store mapping nodes level source mapAt levelAt status index counter records count empty
  let K := collectInputSize mapping nodes level
  have positive : 1 ≤ K := by dsimp [K,collectInputSize];omega
  have sourceCap : ((Encoding.list Encoding.node).encode nodes).length ≤ K := by dsimp [K,collectInputSize];omega
  have sequenceCap : (Encoding.sequence Encoding.node nodes++[]).length ≤ K := by
    simp only [Encoding.list,List.length_append] at sourceCap
    simpa only [List.append_nil] using (show (Encoding.sequence Encoding.node nodes).length ≤ K by omega)
  have nodeCount : nodes.length ≤ ((Encoding.list Encoding.node).encode nodes).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray,List.size_toArray] using
      Encoding.array_size_le_length Encoding.node nodes.toArray (fun n _=>Encoding.node_positive_length n)
  have countCap : nodes.length ≤ K := nodeCount.trans sourceCap
  have entriesCap := (collectEntries_length_le mapping level 0 nodes).trans countCap
  have loop := collectLoopBudget_cap mapping level 0 nodes [] K positive sequenceCap
    (by dsimp [K,collectInputSize];omega) (by omega) (by dsimp [K,collectInputSize];omega)
  have scaled := Nat.mul_le_mul_right (100000000000000*K^7+6) countCap
  have power : K*K^7=K^8 := by ring
  have loopBound : collectLoopBudget mapping level 0 nodes [] ≤ 100000000000000*K^8+6*K+1 := by
    nlinarith only [loop,scaled,power]
  have header : (store 0).length+1 ≤ K := by rw [source];dsimp [K,collectInputSize];omega
  have headerPow := Nat.pow_le_pow_left header 3
  have finishBase : (collectEntries mapping level 0 nodes).length+1 ≤ 2*K := by omega
  have finishPow := Nat.pow_le_pow_left finishBase 2
  have p1 : K ≤ K^8 := Nat.le_self_pow (by decide) _
  have p2 : K^2 ≤ K^8 := Nat.pow_le_pow_right positive (by decide)
  have p3 : K^3 ≤ K^8 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ K^8 := one_le_pow₀ positive
  refine ⟨time,?_,run⟩
  have size : (store 0).length+(store 1).length+(store 82).length+1=K := by rw [source,mapAt,levelAt];rfl
  rw [size]
  unfold collectCoefficient
  nlinarith only [bound,loopBound,headerPow,finishPow,countCap,entriesCap,p1,p2,p3,one]
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
set_option maxHeartbeats 2000000
private theorem collectEntries_payload_bound (mapping : Array Nat) (level index : Nat)
    (nodes : List Executable.Node) (cap : Nat) (positive : 1 ≤ cap)
    (mapBound : ((Encoding.array Encoding.natural).encode mapping).length ≤ cap)
    (indices : index+nodes.length ≤ cap)
    (nodeBound : ∀ node∈nodes,(Encoding.node.encode node).length ≤ cap) :
    (Encoding.sequence Sort.recordCodec (collectEntries mapping level index nodes)).length ≤
      nodes.length*(48*cap^2) := by
  induction nodes generalizing index with
  | nil => simp [collectEntries,Encoding.sequence]
  | cons node nodes ih =>
    have more := ih (index+1) (by simp only [List.length_cons] at indices;omega)
      (fun n member=>nodeBound n (by simp [member]))
    have remapped := Executable.referenceMap_encoded_polynomial mapping node
    have base : (Encoding.node.encode node).length+((Encoding.array Encoding.natural).encode mapping).length+1 ≤ 3*cap := by
      have := nodeBound node (by simp);omega
    have p2 := Nat.pow_le_pow_left base 2
    have output : (Encoding.node.encode (Executable.referenceMap mapping node)).length ≤ 45*cap^2 := by
      nlinarith only [remapped,p2]
    have indexBound : index ≤ cap := by omega
    have indexSize : index.size ≤ cap := (Nat.size_le.mpr Nat.lt_two_pow_self).trans indexBound
    have linear : cap ≤ cap^2 := Nat.le_self_pow (by decide) _
    have one : 1 ≤ cap^2 := one_le_pow₀ positive
    have record : (Sort.recordCodec.encode (index,Executable.referenceMap mapping node)).length ≤ 48*cap^2 := by
      simp only [Sort.recordCodec,Encoding.product,List.length_append,Encoding.natural_length]
      omega
    by_cases selected : node.level=level
    · simp only [collectEntries,if_pos selected,Encoding.sequence,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · simp only [collectEntries,if_neg selected,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
theorem collectEntries_encoded_cap (mapping : Array Nat) (level index : Nat)
    (nodes : List Executable.Node) (cap : Nat) (positive : 1 ≤ cap)
    (sourceBound : ((Encoding.list Encoding.node).encode nodes).length ≤ cap)
    (mapBound : ((Encoding.array Encoding.natural).encode mapping).length ≤ cap)
    (indices : index+nodes.length ≤ cap) :
    ((Encoding.list Sort.recordCodec).encode (collectEntries mapping level index nodes).reverse).length ≤
      100*cap^3 := by
  have nodeBound (node : Executable.Node) (member : node∈nodes) : (Encoding.node.encode node).length ≤ cap := by
    have bound := Encoding.array_member_length_le Encoding.node nodes.toArray node (by simpa using member)
    simp only [Encoding.array,Encoding.transport] at bound
    exact bound.trans sourceBound
  have payload := collectEntries_payload_bound mapping level index nodes cap positive mapBound indices nodeBound
  have count := collectEntries_length_le mapping level index nodes
  have countBound : (collectEntries mapping level index nodes).length ≤ cap := by omega
  have countBits : (collectEntries mapping level index nodes).length.size ≤ cap :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans countBound
  have sizeBound : nodes.length ≤ cap := by omega
  have scaled := Nat.mul_le_mul_right (48*cap^2) sizeBound
  have power : cap*(48*cap^2)=48*cap^3 := by ring
  rw [power] at scaled
  have linear : cap ≤ cap^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ cap^3 := one_le_pow₀ positive
  simp only [Encoding.list_length,List.length_reverse,List.map_reverse,List.sum_reverse]
  rw [Encoding.sequence_length] at payload
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def mappingWriteRoles : Fin 6 ↪ Fin 96 := ⟨![1,75,3,4,5,6],by decide⟩
def commitSignature : Routine 94 := sequence (move 93 1 68 4)
  (sequence (move 93 0 1 4)
    (sequence (ofProgram (ListPrograms.copyProgram 93 64 0 4))
      (sequence Import.internNode
        (sequence (clear 0) (sequence (clear 1)
          (sequence (move 93 68 1 4) (sequence (clear 64)
            (sequence (move 93 2 64 4) (FieldAccess.writePayload 90 mappingWriteRoles)))))))))
def commitBudget (state : Executable.CanonicalState) (record : Sort.Record) : Nat :=
  let result:=Executable.intern state.1 record.2
  let P:=((Encoding.array Encoding.node).encode state.1).length
  let Q:=(Encoding.node.encode record.2).length
  let M:=((Encoding.array Encoding.natural).encode state.2).length
  8000*(P+Q+1)^4+17*M+7*Q+7*P+
    6*((Encoding.array Encoding.node).encode result.1).length+3*(record.1+1)+17*result.2.size+100
theorem commitSignature_executes (store : Store 94) (state : Executable.CanonicalState)
    (record : Sort.Record) (inside : record.1<state.2.size)
    (queryAt : store 0=Encoding.node.encode record.2)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (slotAt : store 75=List.replicate (record.1+1) true)
    (empty : ∀r:Fin 96,(2≤ r.val ∧ r.val≤37) ∨ r=68 → store r=[]) :
    ∃time≤ commitBudget state record,
      Executes commitSignature store time
        (Function.update (Function.update (Function.update (Function.update store 0 []) 75 [])
          1 ((Encoding.array Encoding.natural).encode (commitRecord state record).2))
          64 ((Encoding.array Encoding.node).encode (commitRecord state record).1)) := by
  let P:=(Encoding.array Encoding.node).encode state.1
  let Q:=Encoding.node.encode record.2
  let M:=(Encoding.array Encoding.natural).encode state.2
  let result:=Executable.intern state.1 record.2
  let R:=(Encoding.array Encoding.node).encode result.1
  have saveMapping:=move_executes 93 (1:Fin 96) 68 4 (by decide) (by decide) (by decide) store
    (empty 4 (by simp))
  rw [mappingAt,empty 68 (by simp),List.append_nil] at saveMapping
  let saved:=Function.update (Function.update store 68 M) 1 []
  have moveQuery:=move_executes 93 (0:Fin 96) 1 4 (by decide) (by decide) (by decide) saved
    (by simp [saved,empty])
  have qAt:saved 0=Q:=by simp [saved,Q,queryAt]
  have qEmpty:saved 1=[]:=by simp [saved]
  rw [qAt,qEmpty,List.append_nil] at moveQuery
  let queried:=Function.update (Function.update saved 1 Q) 0 []
  have copyPool:=copy_executes 93 (64:Fin 96) 0 4 (by decide) (by decide) (by decide) queried
    (by simp [queried,saved,empty])
  have pAt:queried 64=P:=by simp [queried,saved,P,poolAt]
  have pEmpty:queried 0=[]:=by simp [queried]
  rw [pAt,pEmpty,List.append_nil] at copyPool
  let ready:=Function.update queried 0 P
  obtain ⟨internTime,internBound,interning⟩:=Import.internNode_executes ready state.1 record.2
    (by rfl) (by simp [ready,queried,Q]) (by
      intro r lower upper
      have n0:r≠0:=by intro eq;subst r;norm_num at lower
      have n1:r≠1:=by intro eq;subst r;norm_num at lower
      have n68:r≠68:=by intro eq;subst r;norm_num at upper
      simp [ready,queried,saved,n0,n1,n68,empty r (Or.inl ⟨lower,upper⟩)])
  let interned:=Function.update (Function.update ready 2 R) 3 result.2.bits
  have clearPool:=clear_executes (0:Fin 96) interned
  have oldP:interned 0=P:=by simp [interned,ready]
  rw [oldP] at clearPool
  let noPool:=Function.update interned 0 []
  have clearQuery:=clear_executes (1:Fin 96) noPool
  have oldQ:noPool 1=Q:=by simp [noPool,interned,ready,queried]
  rw [oldQ] at clearQuery
  let noQuery:=Function.update noPool 1 []
  have restoreMapping:=move_executes 93 (68:Fin 96) 1 4 (by decide) (by decide) (by decide) noQuery
    (by simp [noQuery,noPool,interned,ready,queried,saved,empty])
  have savedM:noQuery 68=M:=by simp [noQuery,noPool,interned,ready,queried,saved]
  have emptyM:noQuery 1=[]:=by simp [noQuery]
  rw [savedM,emptyM,List.append_nil] at restoreMapping
  let restored:=Function.update (Function.update noQuery 1 M) 68 []
  have clearOriginal:=clear_executes (64:Fin 96) restored
  have original:restored 64=P:=by simp [restored,noQuery,noPool,interned,ready,queried,saved,P,poolAt]
  rw [original] at clearOriginal
  let noOriginal:=Function.update restored 64 []
  have moveResult:=move_executes 93 (2:Fin 96) 64 4 (by decide) (by decide) (by decide) noOriginal
    (by simp [noOriginal,restored,noQuery,noPool,interned,ready,queried,saved,empty])
  have resultAt:noOriginal 2=R:=by simp [noOriginal,restored,noQuery,noPool,interned]
  have resultEmpty:noOriginal 64=[]:=by simp [noOriginal]
  rw [resultAt,resultEmpty,List.append_nil] at moveResult
  let pooled:=Function.update (Function.update noOriginal 64 R) 2 []
  obtain ⟨writeTime,writeBound,writing⟩:=FieldAccess.writePayload_executes 90 mappingWriteRoles pooled
    (by simp [mappingWriteRoles,pooled,noOriginal,restored,noQuery,noPool,interned,ready,queried,saved,empty])
    (by simp [mappingWriteRoles,pooled,noOriginal,restored,noQuery,noPool,interned,ready,queried,saved,empty])
    (by simp [mappingWriteRoles,pooled,noOriginal,restored,noQuery,noPool,interned,ready,queried,saved,empty])
  have mapValue:pooled (mappingWriteRoles 0)=M:=by simp [mappingWriteRoles,pooled,noOriginal,restored]
  have slotValue:pooled (mappingWriteRoles 1)=List.replicate (record.1+1) true:=by
    simp [mappingWriteRoles,pooled,noOriginal,restored,noQuery,noPool,interned,ready,queried,saved,slotAt]
  have indexValue:pooled (mappingWriteRoles 2)=result.2.bits:=by
    simp [mappingWriteRoles,pooled,noOriginal,restored,noQuery,noPool,interned]
  have final:FieldAccess.writePayloadResult mappingWriteRoles pooled=
      Function.update (Function.update (Function.update (Function.update store 0 []) 75 [])
        1 ((Encoding.array Encoding.natural).encode (commitRecord state record).2))
        64 ((Encoding.array Encoding.node).encode (commitRecord state record).1):=by
    unfold FieldAccess.writePayloadResult
    rw [mapValue,slotValue,indexValue,List.length_replicate]
    change Function.update (Function.update (Function.update pooled 75 []) 3 []) 1
      (FieldAccess.replaceFieldWord ((Encoding.array Encoding.natural).encode state.2) (record.1+1)
        (Encoding.natural.encode result.2))=_
    rw [FieldAccess.replaceFieldWord_naturalArray _ _ _ inside]
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> by_cases r2:r=2 <;> by_cases r3:r=3 <;>
      by_cases r64:r=64 <;> by_cases r68:r=68 <;> by_cases r75:r=75 <;>
      simp [commitRecord,Array.set!_eq_setIfInBounds,pooled,noOriginal,restored,noQuery,noPool,
        interned,ready,queried,saved,R,result,r0,r1,r2,r3,r64,r68,r75,empty]
  rw [final] at writing
  refine ⟨_,?_,saveMapping.sequence (moveQuery.sequence (copyPool.sequence (interning.sequence
    (clearPool.sequence (clearQuery.sequence (restoreMapping.sequence (clearOriginal.sequence
      (moveResult.sequence writing))))))))⟩
  rw [mapValue,slotValue,indexValue,List.length_replicate,Encoding.bits_length] at writeBound
  have readyP:ready 0=P:=by simp [ready]
  have readyQ:ready 1=Q:=by simp [ready,queried]
  rw [readyP,readyQ] at internBound
  dsimp only [commitBudget]
  dsimp only [P,Q,M,R,result] at *
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def canonicalReaderRoles : Fin 20 ↪ Fin 96 :=
  ⟨![92,81,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,0,69,74],by decide⟩
def readCanonicalRecord : Routine 94 := relocate Sort.readRecord canonicalReaderRoles
theorem readCanonicalRecord_executes (store : Store 94) (record : Sort.Record) (suffix : List Bool)
    (source : store 92=Sort.recordCodec.encode record++suffix) (status : store 81=[true])
    (e0:store 0=[]) (empty:∀r:Fin 96,2≤ r.val → r.val≤16 → store r=[]) :
    ∃time≤2100*((store 92).length+1)^3,
      Executes readCanonicalRecord store time
        (Function.update (Function.update store 92 suffix) 0 (Sort.recordCodec.encode record)) := by
  let localStore:Store 18:=store ∘ canonicalReaderRoles
  obtain ⟨time,bound,run⟩:=Sort.readRecord_executes localStore record suffix true [] source status (by
    intro r lower upper
    fin_cases r <;> simp_all [localStore,canonicalReaderRoles])
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame Sort.readRecord canonicalReaderRoles store _ localStore
    (Function.update (Function.update localStore 0 suffix) 17 (Sort.recordCodec.encode record)) time rfl _ _ run
  · intro r
    fin_cases r <;> simp [localStore,canonicalReaderRoles]
  · intro r outside
    have n92:r≠92:=fun same=>outside 0 (by simpa [canonicalReaderRoles] using same.symm)
    have n0:r≠0:=fun same=>outside 17 (by simpa [canonicalReaderRoles] using same.symm)
    simp [n92,n0]
def slotCountRoles : CountWorkspace 85 := ⟨![73,75,2,3,4,5,76,6,7,8,79],by decide⟩
def prepareSlot : Routine 94 := sequence (ofProgram (unframeProgram 93 0 72 4))
  (sequence (frameRoutine 93 72 73 4)
    (sequence (ofProgram (ListPrograms.copyProgram 93 1 79 4))
      (sequence (boundedCount 85 slotCountRoles)
        (sequence (clear 73) (sequence (clear 76) (pushBit 75 true))))))
theorem prepareSlot_executes (store:Store 94) (mapping:Array Nat) (record:Sort.Record)
    (inside : record.1 < mapping.size)
    (source:store 0=Sort.recordCodec.encode record)
    (mappingAt:store 1=(Encoding.array Encoding.natural).encode mapping)
    (empty:∀r:Fin 96,(2≤ r.val ∧ r.val≤8) ∨ r∈({72,73,75,76,79}:Finset (Fin 96)) → store r=[]) :
    ∃time≤100*((store 0).length+(store 1).length+1)^3,
      Executes prepareSlot store time
        (Function.update (Function.update store 0 (Encoding.node.encode record.2))
          75 (List.replicate (record.1+1) true)) := by
  let M:=(Encoding.array Encoding.natural).encode mapping
  let I:=Encoding.natural.encode record.1
  have unframe:=unframe_canonical_executes 93 (0:Fin 96) 72 4 (by decide) (by decide) (by decide)
    store record.1.bits (Encoding.node.encode record.2)
    (by simpa [Sort.recordCodec,Encoding.product,Encoding.natural] using source)
    (empty 4 (by simp))
  rw [empty 72 (by simp),List.append_nil] at unframe
  let split:=Function.update (Function.update store 0 (Encoding.node.encode record.2)) 72 record.1.bits
  have frame:=frame_executes_updates 93 (72:Fin 96) 73 4 (by decide) (by decide) (by decide) split
    (by simp [split,empty])
  have payload:split 72=record.1.bits:=by simp [split]
  have outEmpty:split 73=[]:=by simp [split,empty]
  rw [payload,outEmpty,List.append_nil] at frame
  let framed:=Function.update (Function.update split 72 []) 73 I
  have copying:=copy_executes 93 (1:Fin 96) 79 4 (by decide) (by decide) (by decide) framed
    (by simp [framed,split,empty])
  have mapValue:framed 1=M:=by simp [framed,split,M,mappingAt]
  have budgetEmpty:framed 79=[]:=by simp [framed,split,empty]
  rw [mapValue,budgetEmpty,List.append_nil] at copying
  let ready:=Function.update framed 79 M
  obtain ⟨countTime,countBound,countRun⟩:=boundedNatural_executes 85 slotCountRoles ready record.1
    (by simp [slotCountRoles,ready,framed,I])
    (by simp [slotCountRoles,ready,framed,split,empty]) (by
      intro r member
      fin_cases r <;> simp_all [slotCountRoles,ready,framed,split])
  have encodedBound:mapping.size≤ M.length:=
    Encoding.array_size_le_length Encoding.natural mapping (by intro n _;rw [Encoding.natural_length];omega)
  have fits:record.1≤ M.length:=by omega
  have budgetAt:ready (slotCountRoles 10)=M:=by simp [slotCountRoles,ready]
  have counted:boundedNaturalResult 85 slotCountRoles ready record.1=
      Function.update (Function.update (Function.update ready 75 (List.replicate record.1 true)) 79 []) 76 [true]:=by
    simp [boundedNaturalResult,slotCountRoles,ready,framed,split,empty,fits]
  rw [counted] at countRun
  let converted:=Function.update (Function.update (Function.update ready 75 (List.replicate record.1 true)) 79 []) 76 [true]
  have clearHeader:=clear_executes (73:Fin 96) converted
  have headerAt:converted 73=I:=by simp [converted,ready,framed]
  rw [headerAt] at clearHeader
  let noHeader:=Function.update converted 73 []
  have clearFlag:=clear_executes (76:Fin 96) noHeader
  have flagAt:noHeader 76=[true]:=by simp [noHeader,converted]
  rw [flagAt,List.length_singleton] at clearFlag
  let cleaned:=Function.update noHeader 76 []
  have increment:=pushBit_executes (75:Fin 96) true cleaned
  have slotAt:cleaned 75=List.replicate record.1 true:=by simp [cleaned,noHeader,converted]
  rw [slotAt,←List.replicate_succ] at increment
  have final:Function.update cleaned 75 (List.replicate (record.1+1) true)=
      Function.update (Function.update store 0 (Encoding.node.encode record.2))
        75 (List.replicate (record.1+1) true):=by
    funext r
    by_cases r0:r=0 <;> by_cases r72:r=72 <;> by_cases r73:r=73 <;>
      by_cases r75:r=75 <;> by_cases r76:r=76 <;> by_cases r79:r=79 <;>
      simp [cleaned,noHeader,converted,ready,framed,split,r0,r72,r73,r75,r76,r79,empty]
  rw [final] at increment
  refine ⟨_,?_,unframe.sequence (frame.sequence (copying.sequence (countRun.sequence
    (clearHeader.sequence (clearFlag.sequence increment)))))⟩
  rw [budgetAt] at countBound
  have indexBound:I.length≤(store 0).length:=by
    rw [source]
    simp only [Sort.recordCodec,Encoding.product,List.length_append,I]
    omega
  have bitsBound:record.1.bits.length≤ I.length:=by
    simp only [I,Encoding.natural_length,Encoding.bits_length];omega
  change countTime≤64*(M.length+I.length+1)^3 at countBound
  have mapLength:M.length=(store 1).length:=congrArg List.length mappingAt.symm
  rw [mapLength] at countBound
  have cubic:((store 1).length+I.length+1)^3≤((store 0).length+(store 1).length+1)^3:=by
    apply Nat.pow_le_pow_left;omega
  have cost:=countBound.trans (Nat.mul_le_mul_left 64 cubic)
  have linear:(store 0).length+(store 1).length+1≤((store 0).length+(store 1).length+1)^3:=
    Nat.le_self_pow (by decide) _
  dsimp only [M]
  rw [←mappingAt]
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def CommitScratch (store : Store 94) : Prop :=
  ∀ r : Fin 96,r.val ≤ 79 → r≠1 → r≠64 → store r=[]
def commitStep : Routine 94 := sequence readCanonicalRecord (sequence prepareSlot commitSignature)
def commitStepBudget (state : Executable.CanonicalState) (record : Sort.Record) (length : Nat) : Nat :=
  2100*(length+1)^3+
    100*((Sort.recordCodec.encode record).length+
      ((Encoding.array Encoding.natural).encode state.2).length+1)^3+
    commitBudget state record+2
def commitStepResult (store : Store 94) (state : Executable.CanonicalState)
    (record : Sort.Record) (suffix : List Bool) : Store 94 :=
  Function.update (Function.update (Function.update store 92 suffix)
    1 ((Encoding.array Encoding.natural).encode (commitRecord state record).2))
    64 ((Encoding.array Encoding.node).encode (commitRecord state record).1)
theorem commitRecord_mapping_size (state : Executable.CanonicalState) (record : Sort.Record) :
    (commitRecord state record).2.size=state.2.size := by
  simp [commitRecord]
theorem commitStepResult_scratch (store : Store 94) (state : Executable.CanonicalState)
    (record : Sort.Record) (suffix : List Bool) (empty : CommitScratch store) :
    CommitScratch (commitStepResult store state record suffix) := by
  intro r small n1 n64
  have n92 : r≠92 := by intro same;subst r;norm_num at small
  simp [commitStepResult,n92,n1,n64,empty r small n1 n64]
theorem commitStep_executes (store : Store 94) (state : Executable.CanonicalState)
    (record : Sort.Record) (suffix : List Bool) (inside : record.1 < state.2.size)
    (source : store 92=Sort.recordCodec.encode record++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (status : store 81=[true]) (empty : CommitScratch store) :
    ∃ time ≤ commitStepBudget state record (store 92).length,
      Executes commitStep store time (commitStepResult store state record suffix) := by
  have e0 := empty 0 (by decide) (by decide) (by decide)
  have e75 := empty 75 (by decide) (by decide) (by decide)
  obtain ⟨tr,br,rr⟩ := readCanonicalRecord_executes store record suffix source status e0 (by
    intro r lower upper
    apply empty r (by omega)
    · intro same;subst r;norm_num at lower
    · intro same;subst r;norm_num at upper)
  let read := Function.update (Function.update store 92 suffix) 0 (Sort.recordCodec.encode record)
  have readEmpty (r : Fin 96) (small : r.val ≤ 79) (n0 : r≠0) (n1 : r≠1) (n64 : r≠64) : read r=[] := by
    have n92 : r≠92 := by intro same;subst r;norm_num at small
    simp [read,n0,n92,empty r small n1 n64]
  obtain ⟨ts,bs,rs⟩ := prepareSlot_executes read state.2 record inside
    (by simp [read]) (by simp [read,mappingAt]) (by
      intro r eligible
      rcases eligible with ⟨lo,hi⟩|member
      · apply readEmpty r (by omega) <;> intro same <;> subst r <;> norm_num at *
      · simp only [Finset.mem_insert,Finset.mem_singleton] at member
        rcases member with rfl|rfl|rfl|rfl|rfl <;> apply readEmpty <;> decide)
  let ready := Function.update (Function.update read 0 (Encoding.node.encode record.2))
    75 (List.replicate (record.1+1) true)
  obtain ⟨tc,bc,rc⟩ := commitSignature_executes ready state record inside
    (by simp [ready]) (by simp [ready,read,mappingAt])
    (by simp [ready,read,poolAt]) (by simp [ready]) (by
      intro r eligible
      rcases eligible with ⟨lo,hi⟩|rfl
      · have n0 : r≠0 := by intro same;subst r;norm_num at lo
        have n75 : r≠75 := by intro same;subst r;norm_num at hi
        simp only [ready,Function.update_of_ne n75,Function.update_of_ne n0]
        apply readEmpty r (by omega) n0
        · intro same;subst r;norm_num at lo
        · intro same;subst r;norm_num at hi
      · simpa [ready] using readEmpty 68 (by decide) (by decide) (by decide) (by decide))
  have final : Function.update (Function.update (Function.update (Function.update ready 0 []) 75 [])
      1 ((Encoding.array Encoding.natural).encode (commitRecord state record).2))
      64 ((Encoding.array Encoding.node).encode (commitRecord state record).1)=
      commitStepResult store state record suffix := by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r64 : r=64 <;>
      by_cases r75 : r=75 <;> by_cases r92 : r=92 <;>
      simp [commitStepResult,ready,read,r0,r1,r64,r75,r92,e0,e75]
  rw [final] at rc
  have readSource : read 0=Sort.recordCodec.encode record := by simp [read]
  have readMapping : read 1=(Encoding.array Encoding.natural).encode state.2 := by simp [read,mappingAt]
  rw [readSource,readMapping] at bs
  refine ⟨_,?_,rr.sequence (rs.sequence rc)⟩
  dsimp only [commitStepBudget]
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev commitLoop : Routine 94 := forEach 93 commitStep
def commitLoopBudget (state : Executable.CanonicalState) : List Sort.Record → List Bool → Nat
  | [],_ => 1
  | record::records,suffix =>
      commitStepBudget state record (Encoding.sequence Sort.recordCodec (record::records)++suffix).length+2+
      commitLoopBudget (commitRecord state record) records suffix
def commitLoopResult (store : Store 94) (state : Executable.CanonicalState)
    (records : List Sort.Record) (suffix : List Bool) : Store 94 :=
  let next := records.foldl commitRecord state
  Function.update (Function.update (Function.update (Function.update store 92 suffix)
    1 ((Encoding.array Encoding.natural).encode next.2))
    64 ((Encoding.array Encoding.node).encode next.1)) 93 []
theorem commitLoop_executes (store : Store 94) (state : Executable.CanonicalState)
    (records : List Sort.Record) (suffix : List Bool)
    (inside : ∀ record∈records,record.1 < state.2.size)
    (source : store 92=Encoding.sequence Sort.recordCodec records++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (status : store 81=[true]) (counter : store 93=List.replicate records.length true)
    (empty : CommitScratch store) :
    ∃ time ≤ commitLoopBudget state records suffix,
      Executes commitLoop store time (commitLoopResult store state records suffix) := by
  induction records generalizing store state with
  | nil =>
    have counterEmpty : store 93=[] := by simpa using counter
    have sourceAt : store 92=suffix := by simpa [Encoding.sequence] using source
    obtain ⟨run,halt⟩ := repeat_empty (93:Fin 96) commitStep store counterEmpty
    have final : commitLoopResult store state [] suffix=store := by
      funext r
      by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r92 : r=92 <;>
        by_cases r93 : r=93 <;>
        simp [commitLoopResult,r1,r64,r92,r93,mappingAt,poolAt,sourceAt,counterEmpty]
    exact ⟨1,le_rfl,⟨1,store⟩,run,halt,final.symm⟩
  | cons record records ih =>
    let consumed := Function.update store 93 (List.replicate records.length true)
    have consumedEmpty : CommitScratch consumed := by
      intro r small n1 n64
      have n93 : r≠93 := by intro same;subst r;norm_num at small
      simp [consumed,n93,empty r small n1 n64]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ := commitStep_executes
      consumed state record (Encoding.sequence Sort.recordCodec records++suffix) (inside record (by simp))
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,mappingAt]) (by simp [consumed,poolAt])
      (by simp [consumed,status]) consumedEmpty
    let next := commitRecord state record
    let middle := commitStepResult consumed state record (Encoding.sequence Sort.recordCodec records++suffix)
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih middle next
      (by intro other member;simpa [next,commitRecord_mapping_size] using inside other (by simp [member]))
      (by simp [middle,commitStepResult]) (by simp [middle,commitStepResult,next])
      (by simp [middle,commitStepResult,next]) (by simp [middle,commitStepResult,consumed,status])
      (by simp [middle,commitStepResult,consumed])
      (commitStepResult_scratch consumed state record _ consumedEmpty)
    have iteration := repeat_iteration (93:Fin 96) commitStep store true
      (List.replicate records.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter)
      bodyTime bodyFinish bodyRun bodyHalt
    have final : commitLoopResult middle next records suffix=
        commitLoopResult store state (record::records) suffix := by
      funext r
      by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r92 : r=92 <;>
        by_cases r93 : r=93 <;>
        simp [commitLoopResult,middle,commitStepResult,consumed,next,r1,r64,r92,r93]
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · have same : consumed 92=Encoding.sequence Sort.recordCodec (record::records)++suffix := by
        simpa [consumed] using source
      rw [same] at bodyBound
      change _ ≤ commitStepBudget state record (Encoding.sequence Sort.recordCodec (record::records)++suffix).length+
        2+commitLoopBudget next records suffix
      omega
    · rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Executable
set_option backward.isDefEq.respectTransparency false
theorem collectEntries_slice (source : Vista) (mapping : Array Nat) (level index : Nat)
    (nodes : List Node)
    (lookup : ∀j (within : j<nodes.length),source.node (index+j)=nodes[j]) :
    collectEntries mapping level index nodes=
      Sort.indexedSignatures source mapping
        ((List.range' index nodes.length).filter (fun i=>(source.node i).level==level)) := by
  induction nodes generalizing index with
  | nil => simp [collectEntries,Sort.indexedSignatures]
  | cons node nodes ih =>
    have head : source.node index=node := by
      have h := lookup 0 (by simp)
      change source.node (index+0)=node at h
      simpa only [Nat.add_zero] using h
    have tail : ∀j (within : j<nodes.length),source.node (index+1+j)=nodes[j] := by
      intro j within
      have h := lookup (j+1) (by simpa only [List.length_cons,Nat.add_lt_add_iff_right] using within)
      change source.node (index+(j+1))=nodes[j] at h
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h
    have rest := ih (index+1) tail
    by_cases selected : node.level=level
    · simpa [collectEntries,Sort.indexedSignatures,List.range'_succ,head,selected] using
        congrArg (fun entries=>(index,referenceMap mapping node)::entries) rest
    · simpa [collectEntries,Sort.indexedSignatures,List.range'_succ,head,selected] using rest
theorem collectEntries_source (source : Vista) (mapping : Array Nat) (level : Nat) :
    collectEntries mapping level 0 source.nodes.toList=
      Sort.indexedSignatures source mapping (levelNodes source level) := by
  have selected := collectEntries_slice source mapping level 0 source.nodes.toList (by
    intro j within
    have inside : j<source.nodes.size := by simpa only [Array.length_toList] using within
    simp [Vista.node,Array.getElem?_eq_getElem inside])
  simpa [List.range'_eq_map_range,levelNodes] using selected
theorem collectEntries_index_bounds (mapping : Array Nat) (level index : Nat) (nodes : List Node)
    (record : Sort.Record) (member : record∈collectEntries mapping level index nodes) :
    index≤ record.1 ∧ record.1 < index+nodes.length := by
  induction nodes generalizing index with
  | nil => simp [collectEntries] at member
  | cons node nodes ih =>
    simp only [collectEntries] at member
    split at member
    · rcases List.mem_cons.mp member with same|rest
      · subst record;simp
      · obtain ⟨lower,upper⟩ := ih (index+1) rest
        simp only [List.length_cons]
        omega
    · obtain ⟨lower,upper⟩ := ih (index+1) member
      simp only [List.length_cons]
      omega
theorem collectEntries_index_lt (source : Vista) (mapping : Array Nat) (level : Nat)
    (record : Sort.Record) (member : record∈collectEntries mapping level 0 source.nodes.toList) :
    record.1<source.nodes.size := by
  have bounded := (collectEntries_index_bounds mapping level 0 source.nodes.toList record member).2
  simpa only [Nat.zero_add,Array.length_toList] using bounded
end Counting.StackMachine.DagUpdate.Canonical
end


