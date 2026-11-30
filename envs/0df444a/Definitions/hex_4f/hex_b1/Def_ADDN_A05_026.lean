-- Prove2me | Definitions.hex_4f.hex_b1.Def_ADDN_A05_026
-- name    : ADDN_A05_026
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:33:42.694047+00:00
-- url     : https://prove2.me/theorems/4fb159d8-e089-5b6c-b3a5-9d003a5e04da
-- title:
--   ADDN library part A05_026
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.AuditPostSolverSpec`, `Counting.StackDagAddCountPrepare`, `Counting.StackDagAddCount`, `Counting.StackDagAddCountBounds`, `Counting.StackVistaMessageMerge`, `Counting.StackDagReindexApply`, `Counting.StackDagReindexStep`, `Counting.StackDagReindexLoop`, `Counting.StackDagReindexIncoming`, `Counting.StackDagReindexUniform`, `Counting.StackDagReindexBounds`, `Counting.StackDagNodeIncoming`, `Counting.StackDagNodeMap`, `Counting.RealizabilityCompactArcTable` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A04_011`, `Definitions.Def_ADDN_A04_028`, `Definitions.Def_ADDN_A04_036`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_3f.hex_4b.Def_ADDN_A04_011
import Definitions.hex_3c.hex_ad.Def_ADDN_A04_028
import Definitions.hex_41.hex_e6.Def_ADDN_A04_036
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPostSolver
def result (vista : Executable.Vista) (candidate anchor : Nat)
    (values : Option (Array Rat)) : Option (Array Nat) := do
  let natural←AuditCandidate.result values candidate
  let weights:=Executable.propagateWeights vista anchor natural
  if Executable.auditBalance vista weights anchor then some weights else none
theorem auditSuffix_after_result (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Option (Array Rat)) :
    Executable.auditSuffix? vista candidate last anchor values = do
      let weights←result vista candidate anchor values
      if !(Executable.levelNodes vista anchor).all (fun v=>
        ((Executable.levelNodes vista last).filter (fun descendant=>
          Executable.ascend vista (last-anchor) descendant==some v)).length ≤
          (weights[v]?.getD 0)) then none else
        return ⟨anchor,weights⟩ := by
  cases values with
  | none=>rfl
  | some values=>
    cases converted : Executable.positiveNaturals? values with
    | none=>simp [Executable.auditSuffix?,result,AuditCandidate.result,AuditPositive.result,converted]
    | some natural=>
      by_cases sum : natural.sum=candidate
      · by_cases balance : Executable.auditBalance vista (Executable.propagateWeights vista anchor natural) anchor=true
        · simp [Executable.auditSuffix?,result,AuditCandidate.result,AuditPositive.result,
            converted,sum,←Executable.auditBalance_eq,balance]
        · simp [Executable.auditSuffix?,result,AuditCandidate.result,AuditPositive.result,
            converted,sum,←Executable.auditBalance_eq,balance]
      · simp [Executable.auditSuffix?,result,AuditCandidate.result,AuditPositive.result,converted,sum]
theorem failure_rejects (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Option (Array Rat)) (failure : result vista candidate anchor values=none) :
    Executable.auditSuffix? vista candidate last anchor values=none := by
  rw [auditSuffix_after_result,failure]
  rfl
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def prepareEdges (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (pushBit (w 4) true)
    (sequence (readListHeader (extra+3) w.header) (initializePending extra w))
variable {extra : Nat}
def prepared (w : AddWorkspace extra) (store : Store (extra+18))
    (count : Nat) (edges : List (Nat×Nat)) (suffix : List Bool) : Store (extra+18) :=
  Function.update (Function.update (Function.update store
    (w 0) (Encoding.sequence edgeCodec edges++suffix))
    (w 17) (List.replicate edges.length true)) (w 4) [decide (count≠0)]
theorem prepareEdges_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (count : Nat) (edges : List (Nat×Nat)) (suffix : List Bool)
    (source : store (w 0)=(Encoding.list edgeCodec).encode edges++suffix)
    (increment : store (w 2)=count.bits) (flag : store (w 4)=[])
    (empty : ∀ j∈headerScratch,store (w j)=[]) :
    ∃ time ≤ 1820*((store (w 0)).length+1)^3+12,
      Executes (prepareEdges extra w) store time (prepared w store count edges suffix) := by
  have starting:=pushBit_executes (w 4) true store
  rw [flag] at starting
  let started:=Function.update store (w 4) [true]
  have headerEmpty (j : Fin 20) (member : j∈headerScratch) : started (w j)=[] := by
    have ne4 : j≠4 := by intro eq;subst j;simp [headerScratch] at member
    simpa [started,w.injective.eq_iff,ne4] using empty j member
  obtain ⟨headerTime,headerBound,headerRun⟩:=readHeader_executes extra w started edges suffix []
    (by simp [started,w.injective.eq_iff,source]) (by simp [started]) headerEmpty
  let read:=Function.update (Function.update started (w 0) (Encoding.sequence edgeCodec edges++suffix))
    (w 17) (List.replicate edges.length true)
  obtain ⟨pendingTime,pendingBound,pendingRun⟩:=initializePending_executes extra w read count []
    (by simp [read,started,w.injective.eq_iff,increment])
    (by simp [read,started,w.injective.eq_iff])
  have final : Function.update read (w 4) [decide (count≠0)]=prepared w store count edges suffix := by
    funext r
    by_cases a : r=w 4
    · subst r;simp [prepared]
    · simp [read,started,prepared,Function.update_apply,a]
  rw [final] at pendingRun
  have sourceLength : (started (w 0)).length=(store (w 0)).length := by simp [started,w.injective.eq_iff]
  rw [sourceLength] at headerBound
  exact ⟨1+1+(headerTime+1+pendingTime),by omega,starting.sequence (headerRun.sequence pendingRun)⟩
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def addCount (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (prepareEdges extra w) (sequence (processAndFlush extra w) (finishEdges extra w))
def addCountBudget (index count : Nat) (edges : List (Nat×Nat)) (sourceLength B : Nat) : Nat :=
  let output:=Executable.addCount index count edges
  1820*(sourceLength+1)^3+
    edges.length*(110*(index.bits.length+count.bits.length+B)+162)+
    14*(index.bits.length+count.bits.length)+
    40*((Encoding.sequence edgeCodec output).length+output.length+1)^2+42
theorem addCount_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (edges : List (Nat×Nat)) (suffix : List Bool) (B : Nat)
    (source : store (w 0)=(Encoding.list edgeCodec).encode edges++suffix)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (empty : ∀ j : Fin 20,j≠0 → j≠1 → j≠2 → store (w j)=[])
    (bitsBound : ∀ edge∈edges,edge.1.bits.length+edge.2.bits.length ≤ B) :
    ∃ time ≤ addCountBudget index count edges (store (w 0)).length B,
      Executes (addCount extra w) store time
        (Function.update (Function.update store (w 0) suffix) (w 3)
          ((Encoding.list edgeCodec).encode (Executable.addCount index count edges))) := by
  have headerEmpty (j : Fin 20) (member : j∈headerScratch) : store (w j)=[] := by
    apply empty j <;> intro eq <;> subst j <;> simp [headerScratch] at member
  obtain ⟨prepareTime,prepareBound,preparing⟩:=prepareEdges_executes extra w store count edges suffix
    source increment (empty 4 (by decide) (by decide) (by decide)) headerEmpty
  let ready:=prepared w store count edges suffix
  have readyEmpty (j : Fin 20) (member : j∈stepScratch) : ready (w j)=[] := by
    have ne0 : j≠0 := by intro eq;subst j;simp [stepScratch] at member
    have ne1 : j≠1 := by intro eq;subst j;simp [stepScratch] at member
    have ne2 : j≠2 := by intro eq;subst j;simp [stepScratch] at member
    have ne4 : j≠4 := by intro eq;subst j;simp [stepScratch] at member
    have ne17 : j≠17 := by intro eq;subst j;simp [stepScratch] at member
    simpa [ready,prepared,w.injective.eq_iff,ne0,ne4,ne17] using empty j ne0 ne1 ne2
  obtain ⟨bodyTime,bodyBound,bodyRun⟩:=processAndFlush_executes extra w ready index count
    (decide (count≠0)) edges suffix [] B
    (by simp [ready,prepared,w.injective.eq_iff])
    (by simp [ready,prepared,w.injective.eq_iff,query])
    (by simp [ready,prepared,w.injective.eq_iff,increment])
    (by simp [ready,prepared]) (by simp [ready,prepared,w.injective.eq_iff])
    (by simp [ready,prepared,w.injective.eq_iff,empty])
    (by simp [ready,prepared,w.injective.eq_iff,empty]) readyEmpty bitsBound
  rw [Counting.DagUpdate.addCountEntries_exact] at bodyRun
  let output:=Executable.addCount index count edges
  let scanned:=bodyResult w ready output suffix []
  have scannedEmpty (j : Fin 20) (member : j∈([6,7,18,19]:List (Fin 20))) : scanned (w j)=[] := by
    have ne0 : j≠0 := by intro eq;subst j;simp at member
    have ne1 : j≠1 := by intro eq;subst j;simp at member
    have ne2 : j≠2 := by intro eq;subst j;simp at member
    have ne3 : j≠3 := by intro eq;subst j;simp at member
    have ne4 : j≠4 := by intro eq;subst j;simp at member
    have ne5 : j≠5 := by intro eq;subst j;simp at member
    have ne17 : j≠17 := by intro eq;subst j;simp at member
    simpa [scanned,bodyResult,ready,prepared,w.injective.eq_iff,ne0,ne3,ne4,ne5,ne17]
      using empty j ne0 ne1 ne2
  obtain ⟨finishTime,finishBound,finishing⟩:=finishEdges_executes extra w scanned output
    (by simp [scanned,bodyResult,w.injective.eq_iff])
    (by simp [scanned,bodyResult,w.injective.eq_iff]) scannedEmpty
  have final : Function.update (Function.update scanned (w 3) ((Encoding.list edgeCodec).encode output)) (w 5) []=
      Function.update (Function.update store (w 0) suffix) (w 3) ((Encoding.list edgeCodec).encode output) := by
    funext r
    by_cases r4 : r=w 4
    · subst r;simp [scanned,bodyResult,w.injective.eq_iff,empty]
    · by_cases r5 : r=w 5
      · subst r;simp [w.injective.eq_iff,empty]
      · by_cases r17 : r=w 17
        · subst r;simp [scanned,bodyResult,w.injective.eq_iff,empty]
        · by_cases r0 : r=w 0 <;> by_cases r3 : r=w 3 <;>
            simp [scanned,bodyResult,ready,prepared,r0,r3,r4,r5,r17]
  rw [final] at finishing
  exact ⟨prepareTime+1+(bodyTime+1+finishTime),by dsimp only [output] at finishBound; dsimp only [addCountBudget];omega,
    preparing.sequence (bodyRun.sequence finishing)⟩
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
theorem edge_bits_le_sequence (edges : List (Nat×Nat)) (edge : Nat×Nat) (member : edge∈edges) :
    edge.1.bits.length+edge.2.bits.length ≤ (Encoding.sequence edgeCodec edges).length := by
  induction edges with
  | nil=>simp at member
  | cons head rest ih=>
    simp only [List.mem_cons] at member
    rcases member with equal|member
    · subst edge
      simp only [Encoding.sequence,edgeCodec,Encoding.product,List.length_append,
        Encoding.natural_length,Encoding.bits_length]
      omega
    · have previous:=ih member
      simp only [Encoding.sequence,List.length_append]
      omega
theorem addCountBudget_polynomial (index count : Nat) (edges : List (Nat×Nat)) (sourceLength : Nat)
    (encoded : (Encoding.sequence edgeCodec edges).length ≤ sourceLength) :
    addCountBudget index count edges sourceLength sourceLength ≤
      10000*(sourceLength+index.bits.length+count.bits.length+1)^3 := by
  let K:=sourceLength+index.bits.length+count.bits.length+1
  have positive : 1 ≤ K := by omega
  have sourceBound : sourceLength ≤ K := by omega
  have headerBound : sourceLength+1 ≤ K := by omega
  have entries:=Executable.incoming_length_le_bits edges
  change edges.length ≤ (Encoding.sequence edgeCodec edges).length at entries
  have outputLength:=Executable.addCount_length_le index count edges
  have outputBits:=Executable.addCount_encoded_length index count edges
  change (Encoding.sequence edgeCodec (Executable.addCount index count edges)).length ≤
    (Encoding.sequence edgeCodec edges).length+2*index.size+2*count.size+2 at outputBits
  rw [←Encoding.bits_length,←Encoding.bits_length] at outputBits
  have rowBound : edges.length ≤ K := by omega
  have stepBound : 110*(index.bits.length+count.bits.length+sourceLength)+162 ≤ 272*K := by omega
  have scanBound:=Nat.mul_le_mul rowBound stepBound
  have finishBound : (Encoding.sequence edgeCodec (Executable.addCount index count edges)).length+
      (Executable.addCount index count edges).length+1 ≤ 4*K := by omega
  have finishPower:=Nat.pow_le_pow_left finishBound 2
  have headerPower:=Nat.pow_le_pow_left headerBound 3
  have queryBound : index.bits.length+count.bits.length ≤ K := by omega
  have square : K ≤ K^2 := by nlinarith only [positive]
  have cube : K^2 ≤ K^3 := by nlinarith only [positive,show 0 ≤ K^2 by omega]
  dsimp only [addCountBudget]
  change _ ≤ 10000*K^3
  nlinarith only [scanBound,finishPower,headerPower,queryBound,square,cube,positive]
theorem addCount_executes_polynomial (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (edges : List (Nat×Nat)) (suffix : List Bool)
    (source : store (w 0)=(Encoding.list edgeCodec).encode edges++suffix)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (empty : ∀ j : Fin 20,j≠0 → j≠1 → j≠2 → store (w j)=[]) :
    ∃ time ≤ 10000*((store (w 0)).length+(store (w 1)).length+(store (w 2)).length+1)^3,
      Routine.Executes (addCount extra w) store time
        (Function.update (Function.update store (w 0) suffix) (w 3)
          ((Encoding.list edgeCodec).encode (Executable.addCount index count edges))) := by
  have streamBound : (Encoding.sequence edgeCodec edges).length ≤ (store (w 0)).length := by
    rw [source]
    simp only [Encoding.list,List.length_append]
    omega
  obtain ⟨time,bound,ran⟩:=addCount_executes extra w store index count edges suffix (store (w 0)).length
    source query increment empty (fun edge member=>(edge_bits_le_sequence edges edge member).trans streamBound)
  refine ⟨time,?_,ran⟩
  rw [query,increment]
  exact bound.trans (addCountBudget_polynomial index count edges (store (w 0)).length streamBound)
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incomingRoles : AddWorkspace 76 :=
  ⟨![75,4,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34],by decide⟩
def finishTail : Routine 94 := sequence (move 93 18 75 0)
  (sequence (clear 1) (sequence (clear 3) (sequence (clear 4) (clear 17))))
def finishedTail (store : Store 94) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update store 75 (store 18)) 18 []) 1 []) 3 []) 4 []) 17 []
theorem finishTail_executes (store : Store 94) (scratch : store 0=[]) (target : store 75=[]) :
    Executes finishTail store
      (6*(store 18).length+(store 1).length+(store 3).length+(store 4).length+(store 17).length+12)
      (finishedTail store) := by
  have moving := move_executes 93 (18:Fin 96) 75 0 (by decide) (by decide) (by decide) store scratch
  rw [target,List.append_nil] at moving
  let moved := Function.update (Function.update store 75 (store 18)) 18 []
  have c1 := clear_executes (1:Fin 96) moved
  have c3 := clear_executes (3:Fin 96) (Function.update moved 1 [])
  have c4 := clear_executes (4:Fin 96) (Function.update (Function.update moved 1 []) 3 [])
  have c17 := clear_executes (17:Fin 96)
    (Function.update (Function.update (Function.update moved 1 []) 3 []) 4 [])
  have run := moving.sequence (c1.sequence (c3.sequence (c4.sequence c17)))
  convert run using 1 <;> first | rfl | (simp [moved];omega)
def mergeTail : Routine 94 := sequence readTail
  (sequence readBottom (sequence (addCount 76 incomingRoles) finishTail))
def mergeTailBudget (mapping : Array Nat) (bottom count : Nat) (edges : List (Nat×Nat)) : Nat :=
  let index := mapping[bottom]?.getD 0
  let mapCode := (Encoding.array Encoding.natural).encode mapping
  let queryCode := Encoding.natural.encode bottom
  let output := (Encoding.list edgeCodec).encode (Executable.addCount index count edges)
  10*bottom.bits.length+5*count.bits.length+10+
    200*(mapCode.length+queryCode.length+1)^3+
    10000*(((Encoding.list edgeCodec).encode edges).length+index.bits.length+count.bits.length+1)^3+
    6*output.length+mapCode.length+queryCode.length+index.bits.length+count.bits.length+15
theorem mergeTail_executes (store : Store 94) (mapping : Array Nat) (bottom count : Nat)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (source : store 70=Encoding.natural.encode bottom++Encoding.natural.encode count++suffix)
    (mapAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (edgesAt : store 75=(Encoding.list edgeCodec).encode edges)
    (empty : ∀ r : Fin 96,r.val≤34 → r≠1 → store r=[]) :
    ∃ time ≤ mergeTailBudget mapping bottom count edges,
      Executes mergeTail store time
        (Function.update (Function.update (Function.update store 70 suffix) 1 []) 75
          ((Encoding.list edgeCodec).encode
            (Executable.addCount (mapping[bottom]?.getD 0) count edges))) := by
  let index := mapping[bottom]?.getD 0
  let read := tailResult store bottom count suffix
  have reading := readTail_executes store bottom count suffix source (by
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl <;> exact empty _ (by decide) (by decide))
  have readEmpty (r : Fin 96) (lo : 4≤ r.val) (hi : r.val≤15) : read r=[] := by
    have n3 : r≠3 := by intro eq;subst r;norm_num at lo
    have n17 : r≠17 := by intro eq;subst r;norm_num at hi
    have n70 : r≠70 := by intro eq;subst r;norm_num at hi
    have n1 : r≠1 := by intro eq;subst r;norm_num at lo
    simp [read,tailResult,n3,n17,n70,empty r (by omega) n1]
  obtain ⟨lookupTime,lookupBound,lookupRun⟩ := readBottom_executes read mapping bottom
    (by simp [read,tailResult,mapAt]) (by simp [read,tailResult]) readEmpty
  let looked := Function.update read 4 index.bits
  obtain ⟨addTime,addBound,addRun⟩ := addCount_executes_polynomial 76 incomingRoles looked index count edges []
    (by simp [looked,read,tailResult,incomingRoles,edgesAt])
    (by simp [looked,incomingRoles]) (by simp [looked,read,tailResult,incomingRoles]) (by
      intro j n0 n1 n2
      fin_cases j <;> simp_all [looked,read,tailResult,incomingRoles])
  let output := (Encoding.list edgeCodec).encode (Executable.addCount index count edges)
  let added := Function.update (Function.update looked 75 []) 18 output
  have finish := finishTail_executes added
    (by simp [added,looked,read,tailResult,empty]) (by simp [added])
  have final : finishedTail added=
      Function.update (Function.update (Function.update store 70 suffix) 1 []) 75 output := by
    funext r
    by_cases r1 : r=1 <;> by_cases r3 : r=3 <;> by_cases r4 : r=4 <;>
      by_cases r17 : r=17 <;> by_cases r18 : r=18 <;> by_cases r70 : r=70 <;>
      by_cases r75 : r=75 <;>
      simp [finishedTail,added,looked,read,tailResult,r1,r3,r4,r17,r18,r70,r75,empty]
  rw [final] at finish
  have ran := reading.sequence (lookupRun.sequence (addRun.sequence finish))
  refine ⟨_,?_,ran⟩
  simp only [read,tailResult,Function.update_self,
    Function.update_of_ne (show (1:Fin 96)≠17 by decide),
    Function.update_of_ne (show (1:Fin 96)≠3 by decide),
    Function.update_of_ne (show (1:Fin 96)≠70 by decide),
    Function.update_of_ne (show (3:Fin 96)≠17 by decide),mapAt] at lookupBound
  have addInput : looked (incomingRoles 0)=(Encoding.list edgeCodec).encode edges := by
    simp [looked,read,tailResult,incomingRoles,edgesAt]
  have addQuery : looked (incomingRoles 1)=index.bits := by simp [looked,incomingRoles]
  have addCountAt : looked (incomingRoles 2)=count.bits := by simp [looked,read,tailResult,incomingRoles]
  rw [addInput,addQuery,addCountAt] at addBound
  dsimp only [mergeTailBudget,index,output]
  simp [added,looked,read,tailResult,mapAt,index,output]
  simp only [index,Encoding.natural_length] at lookupBound addBound
  omega
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def addRoles : AddWorkspace 20 :=
  ⟨![2,7,5,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37],by decide⟩
def applyMapped : Routine 38 := sequence (addCount 20 addRoles)
  (sequence (move 37 21 2 9) (sequence (clear 5) (sequence (clear 6) (clear 7))))
def applyMappedResult (store : Store 38) (index count : Nat) (edges : List (Nat×Nat)) : Store 38 :=
  Function.update (Function.update (Function.update (Function.update store 2
    ((Encoding.list edgeCodec).encode (Executable.addCount index count edges))) 5 []) 6 []) 7 []
theorem applyMapped_executes (store : Store 38) (index count : Nat) (edges : List (Nat×Nat))
    (source : store 2=(Encoding.list edgeCodec).encode edges)
    (query : store 7=index.bits) (increment : store 5=count.bits)
    (empty : ∀ r : Fin 40,r=9 ∨ (21 ≤ r.val ∧ r.val ≤ 37) → store r=[]) :
    ∃ time ≤ 10000*((store 2).length+index.bits.length+count.bits.length+1)^3+
        6*((Encoding.list edgeCodec).encode (Executable.addCount index count edges)).length+
        count.bits.length+(store 6).length+index.bits.length+12,
      Executes applyMapped store time (applyMappedResult store index count edges) := by
  have workEmpty (j : Fin 20) (n0 : j≠0) (n1 : j≠1) (n2 : j≠2) : store (addRoles j)=[] := by
    fin_cases j <;> simp_all [addRoles]
  obtain ⟨updateTime,updateBound,updating⟩:=addCount_executes_polynomial 20 addRoles store index count edges []
    (by simpa [addRoles] using source) query increment workEmpty
  let code:=(Encoding.list edgeCodec).encode (Executable.addCount index count edges)
  let updated:=Function.update (Function.update store 2 []) 21 code
  change Executes (addCount 20 addRoles) store updateTime updated at updating
  change updateTime ≤ 10000*((store 2).length+(store 7).length+(store 5).length+1)^3 at updateBound
  rw [query,increment] at updateBound
  have moving:=move_executes 37 (21:Fin 40) 2 9 (by decide) (by decide) (by decide) updated
    (by simp [updated,empty])
  have sourceAt : updated 21=code := by simp [updated]
  have outputAt : updated 2=[] := by simp [updated]
  rw [sourceAt,outputAt,List.append_nil] at moving
  let moved:=Function.update store 2 code
  have movedEq : Function.update (Function.update updated 2 code) 21 []=moved := by
    funext r
    by_cases a : r=2 <;> by_cases b : r=21 <;> simp [updated,moved,a,b,empty]
  rw [movedEq] at moving
  have clearCount:=clear_executes (5:Fin 40) moved
  have countAt : moved 5=count.bits := by simp [moved,increment]
  rw [countAt] at clearCount
  let countCleared:=Function.update moved 5 []
  have clearHeader:=clear_executes (6:Fin 40) countCleared
  have headerAt : countCleared 6=store 6 := by simp [countCleared,moved]
  rw [headerAt] at clearHeader
  let headerCleared:=Function.update countCleared 6 []
  have clearQuery:=clear_executes (7:Fin 40) headerCleared
  have queryAt : headerCleared 7=index.bits := by simp [headerCleared,countCleared,moved,query]
  rw [queryAt] at clearQuery
  refine ⟨_,?_,updating.sequence (moving.sequence (clearCount.sequence (clearHeader.sequence clearQuery)))⟩
  dsimp only [code]
  omega
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def step : Routine 38 := sequence readMapped applyMapped
def stepBudget (mapping : List Nat) (edges : List (Nat×Nat)) (index count : Nat) : Nat :=
  let mapped:=mapping[index]?.getD 0
  10*index.bits.length+6*count.bits.length+(Encoding.natural.encode index).length+mapped.bits.length+
    200*(((Encoding.list Encoding.natural).encode mapping).length+(Encoding.natural.encode index).length+1)^3+
    10000*(((Encoding.list edgeCodec).encode edges).length+mapped.bits.length+count.bits.length+1)^3+
    6*((Encoding.list edgeCodec).encode (Executable.addCount mapped count edges)).length+24
theorem step_executes (store : Store 38) (mapping : List Nat) (edges : List (Nat×Nat))
    (index count : Nat) (suffix : List Bool)
    (source : store 0=edgeCodec.encode (index,count)++suffix)
    (mapInput : store 1=(Encoding.list Encoding.natural).encode mapping)
    (accumulator : store 2=(Encoding.list edgeCodec).encode edges)
    (empty : ∀ r : Fin 40,4 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ stepBudget mapping edges index count,
      Executes step store time (Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (Executable.addCount (mapping[index]?.getD 0) count edges))) := by
  obtain ⟨readTime,readBound,reading⟩:=readMapped_executes store mapping index count suffix source mapInput
    (fun r lower upper=>empty r lower (by omega))
  let mapped:=mapping[index]?.getD 0
  let read:=readMappedResult store mapping index count suffix
  have readEmpty (r : Fin 40) (member : r=9 ∨ (21 ≤ r.val ∧ r.val ≤ 37)) : read r=[] := by
    have ne0 : r≠0 := by intro eq;subst r;norm_num at member; omega
    have ne5 : r≠5 := by intro eq;subst r;norm_num at member; omega
    have ne6 : r≠6 := by intro eq;subst r;norm_num at member; omega
    have ne7 : r≠7 := by intro eq;subst r;norm_num at member; omega
    have inside : 4 ≤ r.val ∧ r.val ≤ 37 := by rcases member with rfl|member <;> omega
    simpa [read,readMappedResult,ne0,ne5,ne6,ne7] using empty r inside.1 inside.2
  obtain ⟨applyTime,applyBound,applying⟩:=applyMapped_executes read mapped count edges
    (by simp [read,readMappedResult,accumulator])
    (by simp [read,readMappedResult,mapped])
    (by simp [read,readMappedResult]) readEmpty
  have accumulatorAt : read 2=(Encoding.list edgeCodec).encode edges := by simp [read,readMappedResult,accumulator]
  have headerAt : read 6=Encoding.natural.encode index := by simp [read,readMappedResult]
  rw [accumulatorAt,headerAt] at applyBound
  rw [mapInput] at readBound
  have final : applyMappedResult read mapped count edges=
      Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (Executable.addCount mapped count edges)) := by
    funext r
    by_cases r5 : r=5
    · subst r;simp [applyMappedResult,empty]
    · by_cases r6 : r=6
      · subst r;simp [applyMappedResult,empty]
      · by_cases r7 : r=7
        · subst r;simp [applyMappedResult,empty]
        · by_cases r0 : r=0 <;> by_cases r2 : r=2 <;>
            simp [applyMappedResult,read,readMappedResult,r0,r2,r5,r6,r7]
  rw [final] at applying
  exact ⟨readTime+1+applyTime,by dsimp only [stepBudget];dsimp only [mapped] at applyBound;omega,
    reading.sequence applying⟩
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def remap (mapping : List Nat) (accumulator : List (Nat×Nat)) (edge : Nat×Nat) : List (Nat×Nat) :=
  Executable.addCount (mapping[edge.1]?.getD 0) edge.2 accumulator
abbrev loop : Routine 38 := forEach 3 step
def loopBudget (mapping : List Nat) : List (Nat×Nat) → List (Nat×Nat) → Nat
  | [],_=>1
  | edge::rest,accumulator=>stepBudget mapping accumulator edge.1 edge.2+2+
      loopBudget mapping rest (remap mapping accumulator edge)
def loopResult (store : Store 38) (mapping : List Nat) (source accumulator : List (Nat×Nat))
    (suffix : List Bool) : Store 38 :=
  Function.update (Function.update (Function.update store 0 suffix) 3 []) 2
    ((Encoding.list edgeCodec).encode (source.foldl (remap mapping) accumulator))
theorem loop_executes (store : Store 38) (mapping : List Nat) (source accumulator : List (Nat×Nat))
    (suffix : List Bool)
    (input : store 0=Encoding.sequence edgeCodec source++suffix)
    (mapInput : store 1=(Encoding.list Encoding.natural).encode mapping)
    (current : store 2=(Encoding.list edgeCodec).encode accumulator)
    (counter : store 3=List.replicate source.length true)
    (empty : ∀ r : Fin 40,4 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ loopBudget mapping source accumulator,
      Executes loop store time (loopResult store mapping source accumulator suffix) := by
  induction source generalizing store accumulator with
  | nil=>
    have counterEmpty : store 3=[] := by simpa using counter
    have sourceAt : store 0=suffix := by simpa [Encoding.sequence] using input
    obtain ⟨ran,halted⟩:=repeat_empty (3:Fin 40) step store counterEmpty
    have final : loopResult store mapping [] accumulator suffix=store := by
      funext r
      by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> by_cases r3 : r=3 <;>
        simp [loopResult,r0,r2,r3,current,counterEmpty,sourceAt]
    exact ⟨1,by rfl,⟨1,store⟩,ran,halted,final.symm⟩
  | cons edge source ih=>
    rcases edge with ⟨index,count⟩
    let consumed:=Function.update store 3 (List.replicate source.length true)
    have consumedEmpty (r : Fin 40) (lower : 4 ≤ r.val) (upper : r.val ≤ 37) : consumed r=[] := by
      have ne : r≠3 := by intro eq;subst r;norm_num at lower
      simp [consumed,ne,empty r lower upper]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=step_executes consumed mapping accumulator
      index count (Encoding.sequence edgeCodec source++suffix)
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using input)
      (by simp [consumed,mapInput]) (by simp [consumed,current]) consumedEmpty
    let next:=remap mapping accumulator (index,count)
    let middle:=Function.update (Function.update consumed 0 (Encoding.sequence edgeCodec source++suffix)) 2
      ((Encoding.list edgeCodec).encode next)
    have middleEmpty (r : Fin 40) (lower : 4 ≤ r.val) (upper : r.val ≤ 37) : middle r=[] := by
      have ne0 : r≠0 := by intro eq;subst r;norm_num at lower
      have ne2 : r≠2 := by intro eq;subst r;norm_num at lower
      simp [middle,ne0,ne2,consumedEmpty r lower upper]
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih middle next
      (by simp [middle]) (by simp [middle,consumed,mapInput]) (by simp [middle])
      (by simp [middle,consumed]) middleEmpty
    have firstRun:=repeat_iteration (3:Fin 40) step store true (List.replicate source.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter) bodyTime bodyFinish bodyRun bodyHalt
    have final : loopResult middle mapping source next suffix=
        loopResult store mapping ((index,count)::source) accumulator suffix := by
      funext r
      by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> by_cases r3 : r=3 <;>
        simp [loopResult,middle,consumed,next,r0,r2,r3]
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · change _ ≤ stepBudget mapping accumulator index count+2+loopBudget mapping source next
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incoming : Routine 38 := sequence readHeader loop
theorem incoming_executes (store : Store 38) (mapping : List Nat) (source accumulator : List (Nat×Nat))
    (suffix : List Bool)
    (input : store 0=(Encoding.list edgeCodec).encode source++suffix)
    (mapInput : store 1=(Encoding.list Encoding.natural).encode mapping)
    (current : store 2=(Encoding.list edgeCodec).encode accumulator)
    (empty : ∀ r : Fin 40,3 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 1820*((store 0).length+1)^3+loopBudget mapping source accumulator+5,
      Executes incoming store time (Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (source.foldl (remap mapping) accumulator))) := by
  obtain ⟨headerTime,headerBound,reading⟩:=readHeader_executes store source suffix input
    (fun r lower upper=>empty r lower (by omega))
  let ready:=Function.update (Function.update store 0 (Encoding.sequence edgeCodec source++suffix)) 3
    (List.replicate source.length true)
  have readyEmpty (r : Fin 40) (lower : 4 ≤ r.val) (upper : r.val ≤ 37) : ready r=[] := by
    have ne0 : r≠0 := by intro eq;subst r;norm_num at lower
    have ne3 : r≠3 := by intro eq;subst r;norm_num at lower
    simp [ready,ne0,ne3,empty r (by omega) upper]
  obtain ⟨loopTime,loopBound,loopRun⟩:=loop_executes ready mapping source accumulator suffix
    (by simp [ready]) (by simp [ready,mapInput]) (by simp [ready,current])
    (by simp [ready]) readyEmpty
  have final : loopResult ready mapping source accumulator suffix=
      Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (source.foldl (remap mapping) accumulator)) := by
    funext r
    by_cases r3 : r=3
    · subst r;simp [loopResult,empty]
    · by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> simp [loopResult,ready,r0,r2,r3]
  rw [final] at loopRun
  exact ⟨headerTime+1+loopTime,by omega,reading.sequence loopRun⟩
theorem incoming_referenceMap (store : Store 38) (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool)
    (input : store 0=(Encoding.list edgeCodec).encode node.incoming++suffix)
    (mapInput : store 1=(Encoding.array Encoding.natural).encode mapping)
    (current : store 2=(Encoding.list edgeCodec).encode [])
    (empty : ∀ r : Fin 40,3 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 1820*((store 0).length+1)^3+loopBudget mapping.toList node.incoming []+5,
      Executes incoming store time (Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (Executable.referenceMap mapping node).incoming)) := by
  have same : remap mapping.toList=(fun acc edge=>Executable.addCount (mapping[edge.1]?.getD 0) edge.2 acc) := by
    funext acc edge
    simp [remap]
  have ran:=incoming_executes store mapping.toList node.incoming [] suffix input mapInput current empty
  rw [same] at ran
  simpa only [Executable.referenceMap] using ran
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
set_option backward.isDefEq.respectTransparency false
def uniformBudget (M B W : Nat) : Nat := 20000*(W+M+2*B+2)^3
theorem stepBudget_uniform (mapping : List Nat) (edges : List (Nat×Nat)) (index count M B W : Nat)
    (mapBound : ((Encoding.list Encoding.natural).encode mapping).length ≤ M)
    (mappedBound : (mapping[index]?.getD 0).bits.length ≤ M)
    (edgeBound : index.bits.length+count.bits.length ≤ B)
    (currentBound : ((Encoding.list edgeCodec).encode edges).length ≤ W)
    (nextBound : ((Encoding.list edgeCodec).encode (remap mapping edges (index,count))).length ≤ W) :
    stepBudget mapping edges index count ≤ uniformBudget M B W := by
  let K:=W+M+2*B+2
  have positive : 1 ≤ K := by omega
  have queryLength : (Encoding.natural.encode index).length=2*index.bits.length+1 := by
    simp only [Encoding.natural_length,Encoding.bits_length]
  have readBase : ((Encoding.list Encoding.natural).encode mapping).length+
      (Encoding.natural.encode index).length+1 ≤ K := by omega
  have addBase : ((Encoding.list edgeCodec).encode edges).length+
      (mapping[index]?.getD 0).bits.length+count.bits.length+1 ≤ K := by omega
  have readPower:=Nat.pow_le_pow_left readBase 3
  have addPower:=Nat.pow_le_pow_left addBase 3
  have linear : 10*index.bits.length+6*count.bits.length+(Encoding.natural.encode index).length+
      (mapping[index]?.getD 0).bits.length+
      6*((Encoding.list edgeCodec).encode (Executable.addCount (mapping[index]?.getD 0) count edges)).length+24 ≤ 13*K := by
    change ((Encoding.list edgeCodec).encode (Executable.addCount (mapping[index]?.getD 0) count edges)).length ≤ W at nextBound
    omega
  have cube : K ≤ K^3 := Nat.le_self_pow (by decide) K
  change _ ≤ 20000*K^3
  dsimp only [stepBudget]
  nlinarith only [readPower,addPower,linear,cube]
theorem loopBudget_uniform (mapping : List Nat) (source accumulator : List (Nat×Nat)) (M B W : Nat)
    (mapBound : ((Encoding.list Encoding.natural).encode mapping).length ≤ M)
    (mappedBound : ∀ index : Nat,(mapping[index]?.getD 0).bits.length ≤ M)
    (edgeBound : ∀ edge∈source,edge.1.bits.length+edge.2.bits.length ≤ B)
    (prefixBound : ∀ visited : List (Nat×Nat),visited.IsPrefix source →
      ((Encoding.list edgeCodec).encode (visited.foldl (remap mapping) accumulator)).length ≤ W) :
    loopBudget mapping source accumulator ≤ source.length*(uniformBudget M B W+2)+1 := by
  induction source generalizing accumulator with
  | nil=>simp [loopBudget]
  | cons edge source ih=>
    have currentBound:=prefixBound [] (by simp)
    have nextBound:=prefixBound [edge] (by exact ⟨source,rfl⟩)
    have headBound:=stepBudget_uniform mapping accumulator edge.1 edge.2 M B W mapBound
      (mappedBound edge.1) (edgeBound edge (by simp)) currentBound nextBound
    have tailBound:=ih (remap mapping accumulator edge)
      (fun next member=>edgeBound next (by simp [member])) (by
        intro visited before
        obtain ⟨suffix,equal⟩:=before
        have extended : (edge::visited).IsPrefix (edge::source) := ⟨suffix,by simp [←equal]⟩
        exact prefixBound (edge::visited) extended)
    simp only [loopBudget,List.length_cons]
    nlinarith only [headBound,tailBound]
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine
set_option backward.isDefEq.respectTransparency false
theorem loopBudget_polynomial (mapping : List Nat) (source accumulator : List (Nat×Nat)) :
    loopBudget mapping source accumulator ≤ 100000000*
      (((Encoding.list Encoding.natural).encode mapping).length+
        (Encoding.sequence edgeCodec source).length+(Encoding.sequence edgeCodec accumulator).length+1)^7 := by
  let M:=((Encoding.list Encoding.natural).encode mapping).length
  let B:=(Encoding.sequence edgeCodec source).length
  let A:=(Encoding.sequence edgeCodec accumulator).length
  let S:=M+B+A+1
  have positive : 1 ≤ S := by omega
  have mappedBound (index : Nat) : (mapping[index]?.getD 0).bits.length ≤ M := by
    simpa [M,Encoding.bits_length,Encoding.array,Encoding.transport] using
      Encoding.naturalArray_entry_size_le mapping.toArray index
  have prefixBound (visited : List (Nat×Nat)) (before : visited.IsPrefix source) :
      ((Encoding.list edgeCodec).encode (visited.foldl (remap mapping) accumulator)).length ≤ 5*S^2 := by
    change ((Encoding.list edgeCodec).encode (visited.foldl (fun acc edge=>
      Executable.addCount (mapping[edge.1]?.getD 0) edge.2 acc) accumulator)).length ≤ 5*S^2
    simpa [S,M,B,A,Encoding.array,Encoding.transport,edgeCodec] using
      Executable.reindexPrefix_encoded_polynomial mapping.toArray visited source accumulator before
  have uniform:=loopBudget_uniform mapping source accumulator M B (5*S^2) (by rfl) mappedBound
    (fun edge member=>edge_bits_le_sequence source edge member) prefixBound
  have countBound : source.length ≤ S := by
    have count:=Executable.incoming_length_le_bits source
    change source.length ≤ B at count
    omega
  let K:=5*S^2+M+2*B+2
  have small : M+2*B+2 ≤ 3*S+2 := by dsimp only [S];omega
  have kernel : K ≤ 10*S^2 := by dsimp only [K];nlinarith only [positive,small]
  have power:=Nat.pow_le_pow_left kernel 3
  simp only [mul_pow] at power
  norm_num at power
  change loopBudget mapping source accumulator ≤ source.length*(20000*K^3+2)+1 at uniform
  have growth:=Nat.mul_le_mul countBound (Nat.add_le_add_right (Nat.mul_le_mul_left 20000 power) 2)
  have linear : S ≤ S^7 := Nat.le_self_pow (by decide) S
  change _ ≤ 100000000*S^7
  nlinarith only [uniform,growth,linear,positive]
theorem incoming_executes_polynomial (store : Store 38) (mapping : List Nat) (source accumulator : List (Nat×Nat))
    (suffix : List Bool)
    (input : store 0=(Encoding.list edgeCodec).encode source++suffix)
    (mapInput : store 1=(Encoding.list Encoding.natural).encode mapping)
    (current : store 2=(Encoding.list edgeCodec).encode accumulator)
    (empty : ∀ r : Fin 40,3 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 200000000*((store 0).length+(store 1).length+(store 2).length+1)^7,
      Executes incoming store time (Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (source.foldl (remap mapping) accumulator))) := by
  obtain ⟨time,bound,ran⟩:=incoming_executes store mapping source accumulator suffix input mapInput current empty
  have sourceBits : (Encoding.sequence edgeCodec source).length ≤ (store 0).length := by
    rw [input];simp only [Encoding.list,List.length_append];omega
  have currentBits : (Encoding.sequence edgeCodec accumulator).length ≤ (store 2).length := by
    rw [current];simp only [Encoding.list,List.length_append];omega
  let T:=(store 0).length+(store 1).length+(store 2).length+1
  have positive : 1 ≤ T := by omega
  have poly:=loopBudget_polynomial mapping source accumulator
  have inputBound : ((Encoding.list Encoding.natural).encode mapping).length+
      (Encoding.sequence edgeCodec source).length+(Encoding.sequence edgeCodec accumulator).length+1 ≤ T := by
    rw [←mapInput];omega
  have loopBound:=poly.trans (Nat.mul_le_mul_left 100000000 (Nat.pow_le_pow_left inputBound 7))
  have headerBase : (store 0).length+1 ≤ T := by omega
  have headerDegree : T^3 ≤ T^7 := Nat.pow_le_pow_right positive (by decide)
  have headerBound:=(Nat.pow_le_pow_left headerBase 3).trans headerDegree
  have unit : 1 ≤ T^7 := one_le_pow₀ positive
  refine ⟨time,?_,ran⟩
  change time ≤ 200000000*T^7
  nlinarith only [bound,loopBound,headerBound,unit]
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incomingRoles : Fin 40 ↪ Fin 64 := ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,by
  intro a b equal
  apply Fin.ext
  exact congrArg (fun r : Fin 64=>r.val) equal⟩
def buildIncoming : Routine 62 := sequence (pushBit 2 false) (mapRegisters incomingRoles Reindex.incoming)
theorem buildIncoming_executes (store : Store 62) (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool)
    (input : store 0=(Encoding.list edgeCodec).encode node.incoming++suffix)
    (mapInput : store 1=(Encoding.array Encoding.natural).encode mapping)
    (empty : ∀ r : Fin 64,2 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 200000000*((store 0).length+(store 1).length+2)^7+2,
      Executes buildIncoming store time (Function.update (Function.update store 0 suffix) 2
        ((Encoding.list edgeCodec).encode (Executable.referenceMap mapping node).incoming)) := by
  have starting:=pushBit_executes (2:Fin 64) false store
  rw [empty 2 (by decide) (by decide)] at starting
  let ready:=Function.update store 2 [false]
  let localStore : Store 38:=ready ∘ incomingRoles
  have localWork (r : Fin 40) (lower : 3 ≤ r.val) (upper : r.val ≤ 37) : localStore r=[] := by
    have ne : incomingRoles r≠2 := by intro equal;have value:=congrArg (fun r : Fin 64=>r.val) equal;dsimp [incomingRoles] at value;omega
    simpa [localStore,ready,Function.comp_apply,ne] using empty (incomingRoles r) (by exact Nat.le_trans (by decide) lower) upper
  obtain ⟨time,bound,ran⟩:=Reindex.incoming_executes_polynomial localStore mapping.toList node.incoming [] suffix
    (by simpa [localStore,ready,incomingRoles] using input)
    (by simpa [localStore,ready,incomingRoles,Encoding.array,Encoding.transport] using mapInput)
    (by rfl) localWork
  have same : Reindex.remap mapping.toList=(fun acc edge=>Executable.addCount (mapping[edge.1]?.getD 0) edge.2 acc) := by
    funext acc edge
    simp [Reindex.remap]
  rw [same] at ran
  let target:=Function.update (Function.update store 0 suffix) 2
    ((Encoding.list edgeCodec).encode (Executable.referenceMap mapping node).incoming)
  have relocated : Executes (mapRegisters incomingRoles Reindex.incoming) ready time target := by
    apply relocate_executes_frame Reindex.incoming incomingRoles ready target localStore
      (Function.update (Function.update localStore 0 suffix) 2
        ((Encoding.list edgeCodec).encode (Executable.referenceMap mapping node).incoming)) time rfl _ _ ran
    · intro r
      by_cases r0 : r=0
      · subst r;simp [target,incomingRoles]
      · by_cases r2 : r=2
        · subst r;simp [target,incomingRoles]
        · have n0 : incomingRoles r≠0 := by intro equal;apply r0;apply Fin.ext;exact congrArg (fun r : Fin 64=>r.val) equal
          have n2 : incomingRoles r≠2 := by intro equal;apply r2;apply Fin.ext;exact congrArg (fun r : Fin 64=>r.val) equal
          simp [target,localStore,ready,Function.comp_apply,r0,r2,n0,n2]
    · intro r outside
      have n0 : r≠0 := fun eq=>outside 0 (by simpa [incomingRoles] using eq.symm)
      have n2 : r≠2 := fun eq=>outside 2 (by simpa [incomingRoles] using eq.symm)
      simp [target,ready,n0,n2]
  have inputAt : localStore 0=store 0 := by simp [localStore,ready,incomingRoles]
  have mapAt : localStore 1=store 1 := by simp [localStore,ready,incomingRoles]
  have accumulatorAt : localStore 2=[false] := by simp [localStore,ready,incomingRoles]
  rw [inputAt,mapAt,accumulatorAt] at bound
  simp only [List.length_cons,List.length_nil] at bound
  refine ⟨1+1+time,?_,starting.sequence relocated⟩
  change time ≤ 200000000*((store 0).length+(store 1).length+2)^7 at bound
  omega
end Counting.StackMachine.DagUpdate.NodeMap
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def referenceMap : Routine 62 :=
  sequence readLabels (sequence buildParent (sequence buildIncoming assemble))
def referenceMapBudget (mapping : Array Nat) (node : Executable.Node) (suffix : List Bool) : Nat :=
  let target := Executable.referenceMap mapping node
  5*(node.level.bits.length+(parentNumber node).bits.length+node.degree.bits.length)+11+
  2100*(((Encoding.array Encoding.natural).encode mapping).length+(parentNumber node).size+1)^3+
  (200000000*(((Encoding.list edgeCodec).encode node.incoming).length+suffix.length+
    ((Encoding.array Encoding.natural).encode mapping).length+2)^7+2)+
  (9*(target.level.bits.length+(parentNumber target).bits.length+target.degree.bits.length)+
    2*((Encoding.list edgeCodec).encode target.incoming).length+
    2*(Encoding.node.encode target).length+(parentNumber node).bits.length+35)+3
theorem referenceMap_executes (store : Store 62) (mapping : Array Nat)
    (node : Executable.Node) (suffix : List Bool)
    (input : store 0=Encoding.node.encode node++suffix)
    (mapInput : store 1=(Encoding.array Encoding.natural).encode mapping)
    (empty : ∀ r : Fin 64,2 ≤ r.val → r.val ≤ 48 → store r=[]) :
    ∃ time ≤ referenceMapBudget mapping node suffix,
      Executes referenceMap store time
        (Function.update (Function.update store 0 suffix) 3
          (Encoding.node.encode (Executable.referenceMap mapping node))) := by
  let target := Executable.referenceMap mapping node
  let labels := labelsResult store node suffix
  let parent := Function.update labels 45 (parentNumber target).bits
  let incoming := Function.update (Function.update parent 0 suffix) 2
    ((Encoding.list edgeCodec).encode target.incoming)
  have read := readLabels_executes store node suffix input
    (fun r lower upper=>empty r (by omega) (by omega))
  obtain ⟨parentTime,parentBound,parentRun⟩ := buildParent_executes labels mapping node
    (by simpa [labels,labelsResult] using mapInput)
    (by simp [labels,labelsResult]) (by
      intro r eligible
      fin_cases r <;> simp_all [labels,labelsResult])
  obtain ⟨incomingTime,incomingBound,incomingRun⟩ := buildIncoming_executes parent mapping node suffix
    (by simp [parent,labels,labelsResult,edgeCodec])
    (by simpa [parent,labels,labelsResult] using mapInput) (by
      intro r lower upper
      fin_cases r <;> simp_all [parent,labels,labelsResult])
  have assembled := assemble_executes incoming target
    (by simp [incoming,parent,labels,labelsResult,target,Executable.referenceMap])
    (by simp [incoming,parent])
    (by simp [incoming,parent,labels,labelsResult,target,Executable.referenceMap])
    (by simp [incoming,parent,labels,labelsResult,target,Executable.referenceMap])
    (by rfl)
    (by simp [incoming,parent,labels,labelsResult,empty])
    (by simp [incoming,parent,labels,labelsResult,empty])
    (by simp [incoming,parent,labels,labelsResult,empty])
    (by simp [incoming,parent,labels,labelsResult,empty])
  have final : assembledResult incoming target=
      Function.update (Function.update store 0 suffix) 3 (Encoding.node.encode target) := by
    funext r
    fin_cases r <;> simp [assembledResult,incoming,parent,labels,labelsResult,empty]
  rw [final] at assembled
  have ran := read.sequence (parentRun.sequence (incomingRun.sequence assembled))
  refine ⟨_,?_,ran⟩
  have mappingAt : labels 1=(Encoding.array Encoding.natural).encode mapping := by
    simpa [labels,labelsResult] using mapInput
  have sourceAt : parent 0=(Encoding.list edgeCodec).encode node.incoming++suffix := by
    simp [parent,labels,labelsResult,edgeCodec]
  have parentMappingAt : parent 1=(Encoding.array Encoding.natural).encode mapping := by
    simpa [parent,labels,labelsResult] using mapInput
  have oldParentAt : incoming 41=(parentNumber node).bits := by
    simp [incoming,parent,labels,labelsResult]
  rw [mappingAt] at parentBound
  rw [sourceAt,parentMappingAt,List.length_append] at incomingBound
  rw [oldParentAt]
  dsimp only [referenceMapBudget,target,edgeCodec]
  dsimp only [edgeCodec] at incomingBound
  omega
end Counting.StackMachine.DagUpdate.NodeMap
end
section
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier.CompactGraph
set_option backward.isDefEq.respectTransparency false
theorem arcRowValues_ofFn (tables : Fin 8→List Bool) (width x y xy yx count : Nat) :
    arcRowValues tables width x y xy yx count=
      List.ofFn (fun j : Fin count=>arcCell tables x (y+j.val) (xy+j.val) (yx+j.val*width)) := by
  induction count generalizing y xy yx with
  | zero=>rfl
  | succ count ih=>
    rw [arcRowValues,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Nat.zero_mul,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext j
    congr 1 <;> ring
theorem arcTableValues_ofFn (tables : Fin 8→List Bool) (width x xy count : Nat) :
    arcTableValues tables width x xy count=
      (List.ofFn (fun i : Fin count=>
        arcRowValues tables width (x+i.val) 0 (xy+i.val*width) (x+i.val) width)).flatten := by
  induction count generalizing x xy with
  | zero=>rfl
  | succ count ih=>
    rw [arcTableValues,List.ofFn_succ,List.flatten_cons,ih]
    simp only [Fin.val_zero,Nat.add_zero,Nat.zero_mul,Fin.val_succ]
    congr 1
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    congr 1 <;> ring
theorem arcTableValues_fields (tables : Fin 8→List Bool) (width : Nat) :
    arcTableValues tables width 0 0 width=
      matrixBits (fieldsArc (fieldsFromBits width (tables 0) (tables 1) (tables 2)
        (tables 3) (tables 4) (tables 5) (tables 6) (tables 7))) := by
  rw [arcTableValues_ofFn,matrixBits,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext x
  rw [arcRowValues_ofFn]
  apply congrArg List.ofFn
  funext y
  have encoded : (⟨x.val*width+y.val,by have := x.isLt;have := y.isLt;nlinarith⟩ : Fin (width*width))=
      finProdFinEquiv (x,y) := by
    apply Fin.ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  simp only [Nat.zero_add,encoded,Equiv.symm_apply_apply]
  simp only [arcCell,fieldsArc,fieldsFromBits,Nat.add_comm]
end Counting.StackMachine.RealizabilityCheck
end


