-- Prove2me | Definitions.hex_54.hex_80.Def_ADDN_A02_027
-- name    : ADDN_A02_027
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:27.068215+00:00
-- url     : https://prove2.me/theorems/5480f176-ba7b-5197-a21e-29455d7e1be4
-- title:
--   ADDN library part A02_027
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditAscendBinary`, `Counting.StackAuditAscendBridge`, `Counting.StackAuditAscendPositive`, `Counting.StackAuditAscendStep`, `Counting.StackAuditAscendLoop`, `Counting.StackAuditAscendBounds`, `Counting.StackAuditDescendantAt`, `Counting.StackAuditDescendantAncestor`, `Counting.StackAuditDescendantSelection`, `Counting.StackAuditDescendantPrepare`, `Counting.StackAuditDescendantItem`, `Counting.StackDagReferenceLookup`, `Counting.StackLexState` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.AuditAscend
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def countRoles : CountWorkspace 13 := ⟨![21,18,0,2,3,4,20,5,6,7,22],by decide⟩
def readRoles : Fin 20 ↪ Fin 24 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r : Fin 24=>r.val) same)⟩
def binaryParentAt : Routine 22 := sequence (ofProgram (ListPrograms.copyProgram 21 17 22 23))
  (sequence (boundedCount 13 countRoles)
    (sequence (pushBit 1 true)
      (sequence (relocate readParent readRoles)
        (sequence (clear 18) (discardBit 20)))))
theorem clipped_parent (nodes : List Executable.Node) (index budget : Nat)
    (long : nodes.length≤ budget) :
    nodes[min index budget]?.getD default=nodes[index]?.getD default := by
  by_cases fits : index≤ budget
  · rw [Nat.min_eq_left fits]
  · rw [Nat.min_eq_right (by omega)]
    have missing : nodes[index]?=none := List.getElem?_eq_none (by omega)
    rw [List.getElem?_eq_none long,missing]
theorem binaryParentAt_executes (store : Store 22) (nodes : List Executable.Node) (index : Nat)
    (source : store 17=Encoding.sequence Encoding.node nodes)
    (query : store 21=Encoding.natural.encode index)
    (empty : ∀ r : Fin 24,r≠17 → r≠21 → store r=[]) :
    ∃ time ≤ 200000*((store 17).length+(store 21).length+1)^4,
      Executes binaryParentAt store time
        (Function.update store 2 (DagValidation.parentCode (nodes[index]?.getD default)).bits) := by
  have a:=copy_executes 21 (17:Fin 24) 22 23 (by decide) (by decide) (by decide) store
    (empty 23 (by decide) (by decide))
  rw [empty 22 (by decide) (by decide),List.append_nil] at a
  let copied:=Function.update store 22 (store 17)
  obtain ⟨countTime,countBound,b⟩:=boundedNatural_executes 13 countRoles copied index
    (by simp [copied,countRoles,query]) (by simp [copied,countRoles,empty]) (by
      intro i member;fin_cases i <;> simp_all [copied,countRoles])
  let counted:=boundedNaturalResult 13 countRoles copied index
  let clipped:=min index (store 17).length
  have counter : counted 18=List.replicate clipped true := by
    simp [counted,boundedNaturalResult,countRoles,copied,clipped]
  have status : counted 1=[] := by simp [counted,boundedNaturalResult,countRoles,copied,empty]
  have c:=pushBit_executes (1:Fin 24) true counted
  rw [status] at c
  let prepared:=Function.update counted 1 [true]
  let localStore : Store 18:=prepared ∘ readRoles
  have localSource : localStore 17=Encoding.sequence Encoding.node nodes := by
    simp [localStore,prepared,counted,boundedNaturalResult,countRoles,copied,readRoles,source]
  have localStatus : localStore 1=[true] := by simp [localStore,prepared,readRoles]
  have localEmpty (r : Fin 20) (n1 : r≠1) (n17 : r≠17) (n18 : r≠18) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,prepared,counted,boundedNaturalResult,countRoles,copied,readRoles]
  obtain ⟨readTime,readBound,d⟩:=readParent_executes localStore nodes localSource localStatus localEmpty
  have localCounter : localStore 18=List.replicate clipped true := by
    simpa [localStore,prepared,readRoles] using counter
  rw [localCounter,List.length_replicate] at d readBound
  have entries : nodes.length ≤ (store 17).length := by
    rw [source];exact DagValidation.node_sequence_count_le nodes
  have same:=clipped_parent nodes index (store 17).length entries
  rw [same] at d
  let result:=Function.update counted 2 (DagValidation.parentCode (nodes[index]?.getD default)).bits
  have wide : Executes (relocate readParent readRoles) prepared readTime result := by
    apply relocate_executes_frame readParent readRoles prepared result localStore _ readTime rfl _ _ d
    · intro r
      fin_cases r <;> simp [result,localStore,prepared,readRoles,status]
    · intro r outside
      have n1 : r≠1 := by intro eq;subst r;exact outside 1 rfl
      have n2 : r≠2 := by intro eq;subst r;exact outside 2 rfl
      simp [result,prepared,n1,n2]
  have e:=clear_executes (18:Fin 24) result
  have counterAt : result 18=List.replicate clipped true := by simp [result,counter]
  rw [counterAt,List.length_replicate] at e
  let cleaned:=Function.update result 18 []
  have f:=discardBit_executes (20:Fin 24) cleaned
  have flagAt : cleaned 20=[decide (index≤(store 17).length)] := by
    simp [cleaned,result,counted,boundedNaturalResult,countRoles,copied,empty]
  rw [flagAt,List.tail_cons] at f
  have final : Function.update cleaned 20 []=
      Function.update store 2 (DagValidation.parentCode (nodes[index]?.getD default)).bits := by
    funext r
    fin_cases r <;> simp [cleaned,result,counted,boundedNaturalResult,countRoles,copied,empty]
  rw [final] at f
  have budgetAt : copied (countRoles 10)=store 17 := by simp [copied,countRoles]
  have tableAt : localStore 17=store 17 := by
    simp [localStore,prepared,readRoles,counted,boundedNaturalResult,countRoles,copied]
  rw [budgetAt,←query] at countBound
  rw [tableAt] at readBound
  let K:=(store 17).length+(store 21).length+1
  have clippedBound : clipped≤(store 17).length := Nat.min_le_right _ _
  have twice : (store 17).length+clipped+1≤2*K := by dsimp only [K];omega
  have raised:=readBound.trans (Nat.mul_le_mul_left 10000 (Nat.pow_le_pow_left twice 4))
  have positive : 1≤ K := by dsimp only [K];omega
  have linear : K≤ K^4 := Nat.le_self_pow (by decide) _
  have cube : K^3≤ K^4 := Nat.pow_le_pow_right positive (by decide)
  change countTime≤64*K^3 at countBound
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (wide.sequence (e.sequence f))))⟩
  change _≤200000*K^4
  have tableLength : (store 17).length≤ K := by dsimp only [K];omega
  nlinarith only [raised,countBound,clippedBound,tableLength,linear,cube,positive]
end Counting.StackMachine.AuditAscend
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditAscend
open Routine
theorem binaryParentAt_vista (store : Store 22) (vista : Executable.Vista) (index : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (query : store 21=Encoding.natural.encode index)
    (empty : ∀ r : Fin 24,r≠17 → r≠21 → store r=[]) :
    ∃ time ≤ 200000*((store 17).length+(store 21).length+1)^4,
      Executes binaryParentAt store time
        (Function.update store 2 (indexCode (vista.node index).parent).bits) := by
  simpa only [Array.getElem?_toList,indexCode,DagValidation.parentCode,
    Executable.Vista.node] using binaryParentAt_executes store vista.nodes.toList index source query empty
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def stepPredRoles : Binary.PredWorkspace 24 := ⟨![24,27,0,1,2,3,4,5],by decide⟩
def parentBank : Fin 24 ↪ Fin 32 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r : Fin 32=>r.val) same)⟩
def positiveStep : Routine 30 := sequence (Binary.predecessor 24 stepPredRoles)
  (sequence (frameRoutine 29 27 21 28)
    (sequence (relocate binaryParentAt parentBank)
      (sequence (clear 24) (sequence (move 29 2 24 28) (clear 21)))))
theorem positiveStep_executes (store : Store 30) (vista : Executable.Vista) (code : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=code.bits) (nonzero : code≠0)
    (empty : ∀ r : Fin 32,r.val≤28 → r≠17 → r≠24 → r≠25 → store r=[]) :
    ∃ time ≤ 4000000*((store 17).length+code.size+1)^4,
      Executes positiveStep store time (Function.update store 24 (nextCode vista code).bits) := by
  obtain ⟨predTime,predBound,a⟩:=Binary.predecessor_executes 24 stepPredRoles store code
    (by simp [stepPredRoles,current]) (by
      intro i member;fin_cases i <;> simp_all [stepPredRoles])
  let previous:=Function.update store 27 (code-1).bits
  change Executes _ store predTime previous at a
  have b:=frame_executes_updates 29 (27:Fin 32) 21 28 (by decide) (by decide) (by decide) previous
    (by simp [previous,empty])
  let framed:=Function.update store 21 (Encoding.natural.encode (code-1))
  have framedResult : Function.update (Function.update previous 27 []) 21
      (Encoding.frame (previous 27)++previous 21)=framed := by
    funext r
    by_cases h:r=27 <;> by_cases j:r=21 <;>
      simp [previous,framed,h,j,empty,Encoding.natural]
  rw [framedResult] at b
  change Executes _ previous (5*(code-1).bits.length+4) framed at b
  let localStore : Store 22:=framed ∘ parentBank
  have localEmpty (r : Fin 24) (n17 : r≠17) (n21 : r≠21) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,framed,parentBank]
  obtain ⟨readTime,readBound,c⟩:=binaryParentAt_vista localStore vista (code-1)
    (by simp [localStore,framed,parentBank,source])
    (by simp [localStore,framed,parentBank]) localEmpty
  have outputEq : indexCode (vista.node (code-1)).parent=nextCode vista code := by
    rw [nextCode,if_neg nonzero]
  rw [outputEq] at c
  let found:=Function.update framed 2 (nextCode vista code).bits
  have reading : Executes (relocate binaryParentAt parentBank) framed readTime found := by
    apply relocate_executes_frame binaryParentAt parentBank framed found localStore _ readTime rfl _ _ c
    · intro r;fin_cases r <;> simp [found,localStore,parentBank]
    · intro r outside
      have n2 : r≠2 := by intro eq;subst r;exact outside 2 rfl
      simp [found,n2]
  have d:=clear_executes (24:Fin 32) found
  have oldAt : found 24=code.bits := by simp [found,framed,current]
  rw [oldAt] at d
  let cleared:=Function.update found 24 []
  have e:=move_executes 29 (2:Fin 32) 24 28 (by decide) (by decide) (by decide) cleared
    (by simp [cleared,found,framed,empty])
  have resultAt : cleared 2=(nextCode vista code).bits := by simp [cleared,found]
  have emptyAt : cleared 24=[] := by simp [cleared]
  rw [resultAt,emptyAt,List.append_nil] at e
  let moved:=Function.update (Function.update cleared 24 (nextCode vista code).bits) 2 []
  have f:=clear_executes (21:Fin 32) moved
  have queryAt : moved 21=Encoding.natural.encode (code-1) := by simp [moved,cleared,found,framed]
  rw [queryAt] at f
  have final : Function.update moved 21 []=Function.update store 24 (nextCode vista code).bits := by
    funext r
    by_cases a:r=2 <;> by_cases b:r=21 <;> by_cases c:r=24 <;>
      simp [moved,cleared,found,framed,a,b,c,empty]
  rw [final] at f
  have tableAt : localStore 17=store 17 := by simp [localStore,framed,parentBank]
  have queryLength : localStore 21=Encoding.natural.encode (code-1) := by simp [localStore,framed,parentBank]
  rw [tableAt,queryLength,Encoding.natural_length] at readBound
  have outputBound:=nextCode_size vista code
  rw [←source] at outputBound
  have predecessorBound : (code-1).size≤ code.size := Nat.size_le_size (Nat.sub_le _ _)
  let K:=(store 17).length+code.size+1
  have factor : (store 17).length+(2*(code-1).size+1)+1≤2*K := by dsimp only [K];omega
  have raised:=readBound.trans (Nat.mul_le_mul_left 200000 (Nat.pow_le_pow_left factor 4))
  have positive : 1≤ K := by dsimp only [K];omega
  have linear : K≤ K^4 := Nat.le_self_pow (by decide) _
  have codeBound : code.size+1≤ K := by dsimp only [K];omega
  have sourceBound : (store 17).length≤ K := by dsimp only [K];omega
  refine ⟨_,?_,a.sequence (b.sequence (reading.sequence (d.sequence (e.sequence f))))⟩
  simp only [Encoding.bits_length,Encoding.natural_length]
  change _≤4000000*K^4
  nlinarith only [raised,predBound,outputBound,predecessorBound,codeBound,sourceBound,linear,positive]
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def stepParent : Routine 30 := sequence (DagValidation.emptyFlag 24 26)
  (branchRoutine 26 (skip 30) positiveStep)
theorem stepParent_executes (store : Store 30) (vista : Executable.Vista) (code : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=code.bits)
    (empty : ∀ r : Fin 32,r.val≤28 → r≠17 → r≠24 → r≠25 → store r=[]) :
    ∃ time ≤ 5000000*((store 17).length+code.size+1)^4,
      Executes stepParent store time (Function.update store 24 (nextCode vista code).bits) := by
  have nil_iff : code.bits=[] ↔ code=0 := by
    constructor
    · intro same
      have values:=congrArg Encoding.value same
      simpa only [Encoding.value_bits,Encoding.value] using values
    · rintro rfl;rfl
  have a:=DagValidation.emptyFlag_executes (24:Fin 32) 26 store
  let flagged:=Function.update store 26 [decide (code=0)]
  have flagging : Executes (DagValidation.emptyFlag (24:Fin 32) 26) store
      (DagValidation.emptyFlagCost code.bits) flagged := by
    simpa only [current,empty 26 (by decide) (by decide) (by decide) (by decide),nil_iff,flagged] using a
  have restored : Function.update flagged 26 []=store := by
    simp only [flagged,Function.update_idem]
    rw [←empty 26 (by decide) (by decide) (by decide) (by decide),Function.update_eq_self]
  have flagBound : DagValidation.emptyFlagCost code.bits≤3 := by
    unfold DagValidation.emptyFlagCost;split <;> omega
  have one : 1≤((store 17).length+code.size+1)^4 := Nat.one_le_pow _ _ (by omega)
  by_cases zero : code=0
  · have b:=branch_executes_true (26:Fin 32) (skip 30) positiveStep flagged store [] 0
      (by simp [flagged,zero]) (by rw [restored];exact skip_executes store)
    have final : Function.update store 24 (nextCode vista code).bits=store := by
      rw [nextCode,if_pos zero]
      have currentZero : store 24=[] := by simpa [zero] using current
      change Function.update store 24 []=store
      rw [←currentZero,Function.update_eq_self]
    rw [final]
    exact ⟨_,by omega,flagging.sequence b⟩
  · obtain ⟨time,bound,b⟩:=positiveStep_executes store vista code source current zero empty
    have branch:=branch_executes_false (26:Fin 32) (skip 30) positiveStep flagged
      (Function.update store 24 (nextCode vista code).bits) [] time
      (by simp [flagged,zero]) (by rw [restored];exact b)
    exact ⟨_,by omega,flagging.sequence branch⟩
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
abbrev ascendLoop : Routine 30 := forEach 25 stepParent
def loopResult (store : Store 30) (vista : Executable.Vista) (steps code : Nat) : Store 30 :=
  Function.update (Function.update store 25 []) 24 (walkCode vista steps code).bits
theorem ascendLoop_executes (store : Store 30) (vista : Executable.Vista) (code : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=code.bits)
    (empty : ∀ r : Fin 32,r.val≤28 → r≠17 → r≠24 → r≠25 → store r=[])
    (width : Nat) (codeWidth : code.size≤ width) (tableWidth : (store 17).length≤ width)
    (bits : List Bool) (counter : store 25=bits) :
    ∃ time ≤ bits.length*(5000000*((store 17).length+width+1)^4+2)+1,
      Executes ascendLoop store time (loopResult store vista bits.length code) := by
  induction bits generalizing store code with
  | nil =>
    obtain ⟨ran,halted⟩:=repeat_empty (25:Fin 32) stepParent store counter
    have final : loopResult store vista 0 code=store := by
      funext r
      by_cases a:r=24 <;> by_cases b:r=25 <;>
        simp [loopResult,walkCode,a,b,counter,current]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih =>
    let consumed:=Function.update store 25 bits
    have consumedEmpty (r : Fin 32) (small : r.val≤28) (n17 : r≠17) (n24 : r≠24) (n25 : r≠25) :
        consumed r=[] := by simp [consumed,n25,empty r small n17 n24 n25]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=
      stepParent_executes consumed vista code (by simp [consumed,source])
        (by simp [consumed,current]) consumedEmpty
    let next:=nextCode vista code
    let middle:=Function.update consumed 24 next.bits
    have middleEmpty (r : Fin 32) (small : r.val≤28) (n17 : r≠17) (n24 : r≠24) (n25 : r≠25) :
        middle r=[] := by simp [middle,n24,consumedEmpty r small n17 n24 n25]
    have nextWidth : next.size≤ width := by
      have bound:=nextCode_size vista code
      rw [←source] at bound
      exact bound.trans tableWidth
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih middle next
      (by simp [middle,consumed,source]) (by simp [middle]) middleEmpty nextWidth
      (by simpa [middle,consumed] using tableWidth) (by simp [middle,consumed])
    have first:=repeat_iteration (25:Fin 32) stepParent store bit bits counter
      bodyTime bodyFinish bodyRun bodyHalt
    have final : loopResult middle vista bits.length next=loopResult store vista (bit::bits).length code := by
      funext r
      by_cases a:r=24 <;> by_cases b:r=25 <;>
        simp [loopResult,middle,consumed,walkCode,next,a,b]
    have bodyUniform : bodyTime≤5000000*((store 17).length+width+1)^4 := by
      change bodyTime≤5000000*((store 17).length+code.size+1)^4 at bodyBound
      exact bodyBound.trans (Nat.mul_le_mul_left 5000000 (Nat.pow_le_pow_left (by omega) 4))
    have sameLength : (middle 17).length=(store 17).length := by simp [middle,consumed]
    rw [sameLength] at tailBound
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · simp only [List.length_cons]
      nlinarith only [bodyUniform,tailBound]
    · rw [Machine.run_add,first,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine
set_option backward.isDefEq.respectTransparency false
theorem ascendLoop_polynomial (store : Store 30) (vista : Executable.Vista) (code : Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=code.bits)
    (empty : ∀ r : Fin 32,r.val≤28 → r≠17 → r≠24 → r≠25 → store r=[])
    (bits : List Bool) (counter : store 25=bits) :
    ∃ time ≤ 100000000*((store 17).length+code.size+bits.length+1)^5,
      Executes ascendLoop store time (loopResult store vista bits.length code) := by
  let width:=max code.size (store 17).length
  obtain ⟨time,bound,ran⟩:=ascendLoop_executes store vista code source current empty width
    (Nat.le_max_left _ _) (Nat.le_max_right _ _) bits counter
  let K:=(store 17).length+code.size+bits.length+1
  have positive : 1≤ K := by dsimp only [K];omega
  have factor : (store 17).length+width+1≤2*K := by dsimp only [width,K];omega
  have raised:=Nat.pow_le_pow_left factor 4
  have bodyBound : 5000000*((store 17).length+width+1)^4+2≤80000000*K^4+2 := by
    nlinarith only [raised]
  have rounds : bits.length≤ K := by dsimp only [K];omega
  have productBound:=Nat.mul_le_mul rounds bodyBound
  have linear : K≤ K^5 := Nat.le_self_pow (by decide) _
  have one : 1≤ K^5 := Nat.one_le_pow _ _ positive
  refine ⟨time,?_,ran⟩
  change time≤100000000*K^5
  nlinarith only [bound,productBound,linear,one]
theorem ascendLoop_ascend (store : Store 30) (vista : Executable.Vista) (reference : Option Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=(indexCode reference).bits)
    (empty : ∀ r : Fin 32,r.val≤28 → r≠17 → r≠24 → r≠25 → store r=[])
    (bits : List Bool) (counter : store 25=bits) :
    ∃ time ≤ 100000000*((store 17).length+(indexCode reference).size+bits.length+1)^5,
      Executes ascendLoop store time
        (Function.update (Function.update store 25 []) 24
          (indexCode (reference.bind (Executable.ascend vista bits.length))).bits) := by
  simpa only [loopResult,walkCode_ascend] using
    ascendLoop_polynomial store vista (indexCode reference) source current empty bits counter
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditAscend
open Routine
set_option backward.isDefEq.respectTransparency false
theorem indexCode_injective : Function.Injective indexCode := by
  intro left right same
  cases left <;> cases right <;> simp [indexCode] at same ⊢
  exact same
theorem indexCode_bits_injective : Function.Injective (fun reference=>(indexCode reference).bits) := by
  intro left right same
  apply indexCode_injective
  have value:=congrArg Encoding.value same
  simpa only [Encoding.value_bits] using value
def ancestorEqualityRoles : Fin 6 ↪ Fin 32 := ⟨![24,29,30,0,1,2],by decide⟩
def ancestorEquals : Routine 30 := sequence ascendLoop
  (sequence (Compare.preservingEquality 26 ancestorEqualityRoles) (clear 24))
theorem ancestorEquals_executes (store : Store 30) (vista : Executable.Vista)
    (reference target : Option Nat)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=(indexCode reference).bits)
    (targetAt : store 29=(indexCode target).bits)
    (empty : ∀ r : Fin 32,r.val ≤ 28 → r≠17 → r≠24 → r≠25 → store r=[])
    (bits : List Bool) (counter : store 25=bits) :
    ∃ time  ≤  200000000*((store 17).length+(indexCode reference).size+
        bits.length+(indexCode target).size+1)^5,
      Executes ancestorEquals store time
        (Function.update (Function.update (Function.update store 25 []) 24 []) 30
          (decide (reference.bind (Executable.ascend vista bits.length)=target)::store 30)) := by
  let result:=reference.bind (Executable.ascend vista bits.length)
  let ascended:=Function.update (Function.update store 25 []) 24 (indexCode result).bits
  obtain ⟨ascentTime,ascentBound,a⟩:=ascendLoop_ascend store vista reference source current empty bits counter
  have b:=Compare.preservingEquality_executes 26 ancestorEqualityRoles ascended
    (by simp [ascended,ancestorEqualityRoles,empty])
    (by simp [ascended,ancestorEqualityRoles,empty])
    (by simp [ascended,ancestorEqualityRoles,empty])
  have same : (indexCode result).bits=(indexCode target).bits ↔ result=target :=
    indexCode_bits_injective.eq_iff
  change Executes (Compare.preservingEquality 26 ancestorEqualityRoles) ascended
    (Compare.preservingCost (ascended 24) (ascended 29))
    (Function.update ascended 30 (decide (ascended 24=ascended 29)::ascended 30)) at b
  have leftAt : ascended 24=(indexCode result).bits := by simp [ascended]
  have rightAt : ascended 29=(indexCode target).bits := by simp [ascended,targetAt]
  have outputAt : ascended 30=store 30 := by simp [ascended]
  simp only [leftAt,rightAt,outputAt,same] at b
  let compared:=Function.update ascended 30 (decide (result=target)::store 30)
  have c:=clear_executes (24:Fin 32) compared
  have currentLength : (compared 24).length=(indexCode result).size := by
    simp [compared,ascended,Encoding.bits_length]
  rw [currentLength] at c
  have final : Function.update compared 24 []=
      Function.update (Function.update (Function.update store 25 []) 24 []) 30
        (decide (result=target)::store 30) := by
    funext r
    by_cases currentReg : r=24
    · subst r;simp [compared,ascended]
    · by_cases outputReg : r=30
      · subst r;simp [compared,ascended]
      · simp [compared,ascended,currentReg,outputReg]
  rw [final] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have width:=walkCode_size vista bits.length (indexCode reference)
  rw [walkCode_ascend,←source] at width
  change (indexCode result).size ≤ max (indexCode reference).size (store 17).length at width
  have comparison:=Compare.preservingCost_le (indexCode result).bits (indexCode target).bits
  simp only [Encoding.bits_length] at comparison
  let K:=(store 17).length+(indexCode reference).size+bits.length+(indexCode target).size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have codeWidth : (indexCode result).size ≤ K := by dsimp only [K];omega
  have targetWidth : (indexCode target).size ≤ K := by dsimp only [K];omega
  have ascentPower:=Nat.pow_le_pow_left
    (show (store 17).length+(indexCode reference).size+bits.length+1 ≤ K by dsimp only [K];omega) 5
  have linear : K ≤ K^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^5 := Nat.one_le_pow _ _ positive
  change ascentTime+1+(Compare.preservingCost (indexCode result).bits (indexCode target).bits+
    1+((indexCode result).size+1)) ≤ 200000000*K^5
  nlinarith only [ascentBound,ascentPower,comparison,codeWidth,targetWidth,linear,one]
end Counting.StackMachine.AuditAscend
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
def ancestorRoles : Fin 32 ↪ Fin 40 :=
  ⟨fun r=>if r=30 then 35 else ⟨r.val,by omega⟩,by decide⟩
def runAncestor : Routine 38:=relocate AuditAscend.ancestorEquals ancestorRoles
theorem runAncestor_executes (store : Store 38) (vista : Executable.Vista)
    (index ancestor : Nat) (bits : List Bool)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (current : store 24=(index+1).bits) (target : store 29=(ancestor+1).bits)
    (counter : store 25=bits)
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → r≠24 → r≠25 → store r=[]) :
    ∃ time ≤ 200000000*((store 17).length+(index+1).size+bits.length+(ancestor+1).size+1)^5,
      Executes runAncestor store time
        (Function.update (Function.update (Function.update store 25 []) 24 []) 35
          (decide (Executable.ascend vista bits.length index=some ancestor)::store 35)) := by
  let localStore : Store 30:=store ∘ ancestorRoles
  obtain ⟨time,bound,run⟩:=AuditAscend.ancestorEquals_executes localStore vista (some index) (some ancestor)
    (by simp [localStore,ancestorRoles,source])
    (by simp [localStore,ancestorRoles,AuditAscend.indexCode,current])
    (by simp [localStore,ancestorRoles,AuditAscend.indexCode,target]) (by
      intro r small n17 n24 n25
      fin_cases r <;> simp_all [localStore,ancestorRoles]) bits
    (by simp [localStore,ancestorRoles,counter])
  simp only [Option.bind_some] at run
  let output:=Function.update (Function.update (Function.update store 25 []) 24 []) 35
    (decide (Executable.ascend vista bits.length index=some ancestor)::store 35)
  have relocated : Executes runAncestor store time output := by
    apply relocate_executes_frame AuditAscend.ancestorEquals ancestorRoles store output localStore
      (Function.update (Function.update (Function.update localStore 25 []) 24 []) 30
        (decide (Executable.ascend vista bits.length index=some ancestor)::localStore 30)) time rfl _ _ run
    · intro r
      fin_cases r <;> simp [output,localStore,ancestorRoles]
    · intro r outside
      have n24 : r≠24 := fun same=>outside 24 (by simpa [ancestorRoles] using same.symm)
      have n25 : r≠25 := fun same=>outside 25 (by simpa [ancestorRoles] using same.symm)
      have n35 : r≠35 := fun same=>outside 30 (by simpa [ancestorRoles] using same.symm)
      simp [output,n24,n25,n35]
  refine ⟨time,?_,relocated⟩
  simpa [localStore,ancestorRoles,AuditAscend.indexCode] using bound
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def rejectLevel : Routine 38 := sequence (clear 24)
  (sequence (clear 25) (pushBit 35 false))
theorem rejectLevel_executes (store : Store 38) :
    Executes rejectLevel store ((store 24).length+(store 25).length+5)
      (Function.update (Function.update (Function.update store 25 []) 24 []) 35
        (false::store 35)) := by
  have a:=clear_executes (24:Fin 40) store
  have b:=clear_executes (25:Fin 40) (Function.update store 24 [])
  have c:=pushBit_executes (35:Fin 40) false
    (Function.update (Function.update store 24 []) 25 [])
  have same : Function.update (Function.update store 24 []) 25 []=
      Function.update (Function.update store 25 []) 24 [] := by
    funext r
    by_cases a:r=24 <;> by_cases b:r=25 <;> simp [a,b]
  have combined:=a.sequence (b.sequence c)
  simp only [Function.update_of_ne (by decide : (25:Fin 40)≠24),
    Function.update_of_ne (by decide : (35:Fin 40)≠24),
    Function.update_of_ne (by decide : (35:Fin 40)≠25),same] at combined
  convert combined using 1 <;> first | rfl | omega
def selected : Routine 38 := sequence levelTest (branchRoutine 35 runAncestor rejectLevel)
theorem selected_executes (store : Store 38) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (last ancestor : Nat) (bits : List Bool)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (indexAt : (store 18).length=index.val) (lastAt : store 34=last.bits)
    (current : store 24=(index.val+1).bits) (target : store 29=(ancestor+1).bits)
    (counter : store 25=bits)
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → r≠18 → r≠24 → r≠25 → store r=[]) :
    ∃ time ≤ 400000000*((store 17).length+(index.val+1).size+
        bits.length+(ancestor+1).size+last.size+1)^5,
      Executes selected store time
        (Function.update (Function.update (Function.update (Function.update store 18 []) 25 []) 24 []) 35
          (Executable.descendantSelected vista bits.length last ancestor index.val::store 35)) := by
  obtain ⟨levelTime,levelBound,a⟩:=levelTest_executes store vista index last source indexAt lastAt empty
  let noIndex:=Function.update store 18 []
  let checked:=Function.update noIndex 35 (decide ((vista.node index.val).level=last)::store 35)
  have popped : Function.update checked 35 (store 35)=noIndex := by
    simp [checked,noIndex]
  have clean (r : Fin 40) (small : r.val ≤ 28) (n17 : r≠17) (n24 : r≠24) (n25 : r≠25) :
      noIndex r=[] := by
    by_cases n18:r=18
    · simp [noIndex,n18]
    · simp [noIndex,n18,empty r small n17 n18 n24 n25]
  let K:=(store 17).length+(index.val+1).size+bits.length+(ancestor+1).size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have one : 1 ≤ K^5:=Nat.one_le_pow _ _ positive
  have linear : K ≤ K^5:=Nat.le_self_pow (by decide) _
  have levelLimit : levelTime ≤ 9000*K^5 := levelBound.trans
    (Nat.mul_le_mul_left 9000 ((Nat.pow_le_pow_left (by dsimp only [K];omega) 4).trans
      (Nat.pow_le_pow_right positive (by decide))))
  by_cases same : (vista.node index.val).level=last
  · obtain ⟨ancestorTime,ancestorBound,b⟩:=runAncestor_executes noIndex vista index.val ancestor bits
      (by simp [noIndex,source]) (by simp [noIndex,current]) (by simp [noIndex,target])
      (by simp [noIndex,counter]) clean
    have branch:=branch_executes_true (35:Fin 40) runAncestor rejectLevel checked _ (store 35) ancestorTime
      (by simp [checked,same]) (by rw [popped];exact b)
    have combined:=a.sequence branch
    have ancestorLimit : ancestorTime ≤ 200000000*K^5 := ancestorBound.trans
      (Nat.mul_le_mul_left 200000000 (Nat.pow_le_pow_left (by simp only [noIndex,Function.update_of_ne (by decide : (17:Fin 40)≠18)];dsimp only [K];omega) 5))
    refine ⟨levelTime+1+(1+ancestorTime),?_,?_⟩
    · change levelTime+1+(1+ancestorTime) ≤ 400000000*K^5
      omega
    · simpa [selected,noIndex,Executable.descendantSelected,same] using combined
  · have b:=rejectLevel_executes noIndex
    have branch:=branch_executes_false (35:Fin 40) runAncestor rejectLevel checked _ (store 35)
      ((noIndex 24).length+(noIndex 25).length+5)
      (by simp [checked,same]) (by rw [popped];exact b)
    have combined:=a.sequence branch
    have small : (noIndex 24).length+(noIndex 25).length ≤ K := by
      simp only [noIndex,Function.update_of_ne (by decide : (24:Fin 40)≠18),
        Function.update_of_ne (by decide : (25:Fin 40)≠18),current,counter,Encoding.bits_length]
      dsimp only [K];omega
    refine ⟨levelTime+1+(1+((noIndex 24).length+(noIndex 25).length+5)),?_,?_⟩
    · change levelTime+1+(1+((noIndex 24).length+(noIndex 25).length+5)) ≤ 400000000*K^5
      omega
    · simpa [selected,noIndex,Executable.descendantSelected,same] using combined
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
def prepareSelection : Routine 38 :=
  sequence (ofProgram (ListPrograms.copyProgram 37 36 18 0))
    (sequence (ofProgram (ListPrograms.copyProgram 37 37 24 0))
      (ofProgram (ListPrograms.copyProgram 37 38 25 0)))
def selectionReady (store : Store 38) : Store 38 :=
  Function.update (Function.update (Function.update store 18 (store 36)) 24 (store 37)) 25 (store 38)
theorem prepareSelection_executes (store : Store 38)
    (e0 : store 0=[]) (e18 : store 18=[]) (e24 : store 24=[]) (e25 : store 25=[]) :
    Executes prepareSelection store (5*((store 36).length+(store 37).length+(store 38).length)+8)
      (selectionReady store) := by
  have a:=copy_executes 37 (36:Fin 40) 18 0 (by decide) (by decide) (by decide) store e0
  rw [e18,List.append_nil] at a
  let first:=Function.update store 18 (store 36)
  have b:=copy_executes 37 (37:Fin 40) 24 0 (by decide) (by decide) (by decide) first (by simp [first,e0])
  have bSource : first 37=store 37 := by simp [first]
  have bTarget : first 24=[] := by simp [first,e24]
  rw [bSource,bTarget,List.append_nil] at b
  let second:=Function.update first 24 (store 37)
  have c:=copy_executes 37 (38:Fin 40) 25 0 (by decide) (by decide) (by decide) second (by simp [second,first,e0])
  have cSource : second 38=store 38 := by simp [second,first]
  have cTarget : second 25=[] := by simp [second,first,e25]
  rw [cSource,cTarget,List.append_nil] at c
  convert a.sequence (b.sequence c) using 1 <;> first | rfl | omega
def selectCurrent : Routine 38 := sequence prepareSelection selected
theorem selectCurrent_executes (store : Store 38) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (last ancestor : Nat) (bits : List Bool)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (indexAt : (store 36).length=index.val) (current : store 37=(index.val+1).bits)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (counter : store 38=bits) (flag : store 35=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 14000000000*((store 17).length+bits.length+(ancestor+1).size+last.size+1)^5,
      Executes selectCurrent store time
        (Function.update store 35 [Executable.descendantSelected vista bits.length last ancestor index.val]) := by
  have a:=prepareSelection_executes store (empty 0 (by decide) (by decide))
    (empty 18 (by decide) (by decide)) (empty 24 (by decide) (by decide)) (empty 25 (by decide) (by decide))
  obtain ⟨bodyTime,bodyBound,b⟩:=selected_executes (selectionReady store) vista index last ancestor bits
    (by simp [selectionReady,source]) (by simpa [selectionReady] using indexAt)
    (by simp [selectionReady,lastAt]) (by simp [selectionReady,current])
    (by simp [selectionReady,target]) (by simp [selectionReady,counter]) (by
      intro r small n17 n18 n24 n25
      simp [selectionReady,n18,n24,n25,empty r small n17])
  have final : Function.update (Function.update (Function.update (Function.update (selectionReady store) 18 []) 25 []) 24 []) 35
      (Executable.descendantSelected vista bits.length last ancestor index.val::selectionReady store 35)=
      Function.update store 35 [Executable.descendantSelected vista bits.length last ancestor index.val] := by
    funext r
    by_cases a:r=18 <;> by_cases b:r=24 <;> by_cases c:r=25 <;> by_cases d:r=35 <;>
      simp [selectionReady,a,b,c,d,empty,flag]
  rw [final] at b
  refine ⟨_,?_,a.sequence b⟩
  have nodeCount:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList,←source] at nodeCount
  have width : (index.val+1).size ≤ (store 17).length :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      ((show index.val+1 ≤ vista.nodes.size by have:=index.isLt;omega).trans nodeCount)
  let K:=(store 17).length+bits.length+(ancestor+1).size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have one : 1 ≤ K^5:=Nat.one_le_pow _ _ positive
  have linear : K ≤ K^5:=Nat.le_self_pow (by decide) _
  have bodyLimit : bodyTime ≤ (400000000*2^5)*K^5 := by
    have base : (selectionReady store 17).length+(index.val+1).size+bits.length+
        (ancestor+1).size+last.size+1 ≤ 2*K := by simp only [selectionReady,Function.update_of_ne (by decide : (17:Fin 40)≠25),Function.update_of_ne (by decide : (17:Fin 40)≠24),Function.update_of_ne (by decide : (17:Fin 40)≠18)];dsimp only [K];omega
    calc
      _ ≤ 400000000*(2*K)^5:=bodyBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 5))
      _ = _ := by ring
  have prepLimit : (store 36).length+(store 37).length+(store 38).length ≤ 3*K := by
    rw [indexAt,current,counter,Encoding.bits_length]
    have:=index.isLt
    dsimp only [K];omega
  change 5*((store 36).length+(store 37).length+(store 38).length)+8+1+bodyTime ≤ 14000000000*K^5
  norm_num at bodyLimit
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def advanceIndex : Routine 38 := sequence (DagValidation.incrementRoutine 37 0 37 1) (pushBit 36 true)
theorem advanceIndex_executes (store : Store 38) (index : Nat)
    (e0 : store 0=[]) (e1 : store 1=[]) (current : store 37=(index+1).bits) :
    ∃ time ≤ 4*(index+1).size+9,
      Executes advanceIndex store time
        (Function.update (Function.update store 37 (index+1+1).bits) 36 (true::store 36)) := by
  obtain ⟨time,bound,a⟩:=DagValidation.increment_natural 37 (0:Fin 40) 37 1
    (by decide) (by decide) (by decide) store e0 e1 (index+1) current
  have b:=pushBit_executes (36:Fin 40) true (Function.update store 37 (index+1+1).bits)
  have atIndex : Function.update store 37 (index+1+1).bits 36=store 36 := by simp
  rw [atIndex] at b
  exact ⟨_,by omega,a.sequence b⟩
def countCurrent : Routine 38 := sequence selectCurrent
  (sequence (branchRoutine 35 (pushBit 39 true) (skip 38)) advanceIndex)
def countItemResult (store : Store 38) (index : Nat) (hit : Bool) : Store 38 :=
  Function.update (Function.update (Function.update store 39
    (List.replicate (if hit then 1 else 0) true++store 39)) 37 (index+1+1).bits) 36 (true::store 36)
theorem countCurrent_executes (store : Store 38) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (last ancestor : Nat) (bits : List Bool)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (indexAt : (store 36).length=index.val) (current : store 37=(index.val+1).bits)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (counter : store 38=bits) (flag : store 35=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 15000000000*((store 17).length+bits.length+(ancestor+1).size+last.size+1)^5,
      Executes countCurrent store time
        (countItemResult store index.val (Executable.descendantSelected vista bits.length last ancestor index.val)) := by
  obtain ⟨selectTime,selectBound,a⟩:=selectCurrent_executes store vista index last ancestor bits
    source indexAt current lastAt target counter flag empty
  let hit:=Executable.descendantSelected vista bits.length last ancestor index.val
  let checked:=Function.update store 35 [hit]
  have popped : Function.update checked 35 []=store := by
    simp only [checked,Function.update_idem]
    rw [←flag,Function.update_eq_self]
  let K:=(store 17).length+bits.length+(ancestor+1).size+last.size+1
  have one : 1 ≤ K^5:=Nat.one_le_pow _ _ (by dsimp only [K];omega)
  have linear : K ≤ K^5:=Nat.le_self_pow (by decide) _
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList,←source] at nodes
  have width : (index.val+1).size ≤ K := by
    have size : (index.val+1).size ≤ index.val+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have:=index.isLt
    dsimp only [K];omega
  change selectTime ≤ 14000000000*K^5 at selectBound
  cases answer:hit with
  | false=>
    have actual : Executable.descendantSelected vista bits.length last ancestor index.val=false := answer
    have branch:=branch_executes_false (35:Fin 40) (pushBit 39 true) (skip 38) checked store [] 0
      (by simp [checked,answer]) (by rw [popped];exact skip_executes store)
    obtain ⟨advanceTime,advanceBound,b⟩:=advanceIndex_executes store index.val
      (empty 0 (by decide) (by decide)) (empty 1 (by decide) (by decide)) current
    refine ⟨selectTime+1+(1+0+1+advanceTime),?_,?_⟩
    · change selectTime+1+(1+0+1+advanceTime) ≤ 15000000000*K^5
      omega
    · simpa only [countCurrent,countItemResult,actual,Bool.false_eq_true,if_false,List.replicate_zero,List.nil_append,Function.update_eq_self] using
        a.sequence (branch.sequence b)
  | true=>
    have actual : Executable.descendantSelected vista bits.length last ancestor index.val=true := answer
    have push:=pushBit_executes (39:Fin 40) true store
    let counted:=Function.update store 39 (true::store 39)
    have branch:=branch_executes_true (35:Fin 40) (pushBit 39 true) (skip 38) checked counted [] 1
      (by simp [checked,answer]) (by rw [popped];exact push)
    obtain ⟨advanceTime,advanceBound,b⟩:=advanceIndex_executes counted index.val
      (by simp [counted,empty]) (by simp [counted,empty]) (by simp [counted,current])
    refine ⟨selectTime+1+(1+1+1+advanceTime),?_,?_⟩
    · change selectTime+1+(1+1+1+advanceTime) ≤ 15000000000*K^5
      omega
    · simpa [countCurrent,countItemResult,actual,counted] using a.sequence (branch.sequence b)
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev ReferenceWorkspace (extra : Nat) := Fin 14 ↪ Fin (extra+14)
variable {extra : Nat}
def ReferenceWorkspace.counter (w : ReferenceWorkspace extra) : CountWorkspace (extra+3) :=
  (⟨![1,3,5,6,7,8,4,9,10,11,12],by decide⟩ : Fin 11 ↪ Fin 14).trans w
def ReferenceWorkspace.reader (w : ReferenceWorkspace extra) : Fin 8 ↪ Fin (extra+14) :=
  (⟨![0,3,2,4,5,6,7,8],by decide⟩ : Fin 8 ↪ Fin 14).trans w
def referenceLookup (extra : Nat) (w : ReferenceWorkspace extra) : Routine (extra+12) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+11) (w 0) (w 12) (w 13)))
    (sequence (boundedCount (extra+3) w.counter)
      (sequence (RealizabilityCheck.weightLookup (extra+6) w.reader)
        (sequence (clear (w 3)) (discardBit (w 4)))))
theorem clipped_reference (values : List Nat) (index budget : Nat) (long : values.length ≤ budget) :
    values[min index budget]?.getD 0=values[index]?.getD 0 := by
  by_cases fits : index ≤ budget
  · rw [Nat.min_eq_left fits]
  · have outside : values.length ≤ index := by omega
    rw [Nat.min_eq_right (by omega)]
    simp [List.getElem?_eq_none (by omega : values.length ≤ budget),List.getElem?_eq_none outside]
theorem referenceLookup_executes (extra : Nat) (w : ReferenceWorkspace extra) (store : Store (extra+12))
    (values : List Nat) (index : Nat)
    (source : store (w 0)=(Encoding.list Encoding.natural).encode values)
    (query : store (w 1)=Encoding.natural.encode index)
    (empty : ∀ j : Fin 14,j≠0 → j≠1 → j≠2 → store (w j)=[]) :
    ∃ time ≤ 200*((store (w 0)).length+(store (w 1)).length+1)^3,
      Executes (referenceLookup extra w) store time
        (Function.update store (w 2) ((values[index]?.getD 0).bits++store (w 2))) := by
  have copying:=copy_executes (extra+11) (w 0) (w 12) (w 13)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff])
    store (empty 13 (by decide) (by decide) (by decide))
  rw [empty 12 (by decide) (by decide) (by decide),List.append_nil] at copying
  let copied:=Function.update store (w 12) (store (w 0))
  obtain ⟨countTime,countBound,countRun⟩:=boundedNatural_executes (extra+3) w.counter copied index
    (by simp [ReferenceWorkspace.counter,copied,w.injective.eq_iff,query])
    (by simp [ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty]) (by
      intro i member
      fin_cases i <;> simp_all [ReferenceWorkspace.counter,copied,w.injective.eq_iff])
  let clipped:=min index (store (w 0)).length
  let counted:=boundedNaturalResult (extra+3) w.counter copied index
  have unary : counted (w 3)=List.replicate clipped true := by
    simp [counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,clipped]
  have flag : counted (w 4)=[decide (index ≤ (store (w 0)).length)] := by
    simp [counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty]
  obtain ⟨readTime,readBound,readRun⟩:=RealizabilityCheck.weightLookup_executes (extra+6) w.reader counted values
    (by simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,
      copied,w.injective.eq_iff,source])
    (by simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty])
    (by simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty])
    (by simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty])
    (by simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff,empty])
  have inputLength : values.length ≤ (store (w 0)).length := by
    rw [source]
    have seqBound (xs : List Nat) : xs.length ≤ (Encoding.sequence Encoding.natural xs).length := by
      induction xs with
      | nil=>simp [Encoding.sequence]
      | cons head rest ih=>
        simp only [Encoding.sequence,List.length_append,List.length_cons,Encoding.natural_length]
        omega
    have bounded:=seqBound values
    simp only [Encoding.list,List.length_append]
    omega
  have same:=clipped_reference values index (store (w 0)).length inputLength
  have readerIndex : counted (w.reader 1)=List.replicate clipped true := unary
  rw [readerIndex,List.length_replicate] at readRun readBound
  change Executes _ counted readTime
    (Function.update counted (w 2) ((values[clipped]?.getD 0).bits++counted (w 2))) at readRun
  rw [same] at readRun
  have outputSame : counted (w 2)=store (w 2) := by
    simp [counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff]
  rw [outputSame] at readRun
  let read:=Function.update counted (w 2) ((values[index]?.getD 0).bits++store (w 2))
  have clearing:=clear_executes (w 3) read
  have counterAt : read (w 3)=List.replicate clipped true := by simp [read,w.injective.eq_iff,unary]
  rw [counterAt,List.length_replicate] at clearing
  let cleaned:=Function.update read (w 3) []
  have discarding:=discardBit_executes (w 4) cleaned
  have flagAt : cleaned (w 4)=[decide (index ≤ (store (w 0)).length)] := by
    simp [cleaned,read,w.injective.eq_iff,flag]
  rw [flagAt,List.tail_cons] at discarding
  have final : Function.update cleaned (w 4) []=
      Function.update store (w 2) ((values[index]?.getD 0).bits++store (w 2)) := by
    funext r
    by_cases r3 : r=w 3
    · subst r;simp [cleaned,w.injective.eq_iff,empty]
    · by_cases r4 : r=w 4
      · subst r;simp [w.injective.eq_iff,empty]
      · by_cases r12 : r=w 12
        · subst r;simp [cleaned,read,counted,boundedNaturalResult,ReferenceWorkspace.counter,w.injective.eq_iff,empty]
        · by_cases r2 : r=w 2 <;>
            simp [cleaned,read,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,
              r2,r3,r4,r12]
  rw [final] at discarding
  have inputAt : counted (w.reader 0)=store (w 0) := by
    simp [ReferenceWorkspace.reader,counted,boundedNaturalResult,ReferenceWorkspace.counter,copied,w.injective.eq_iff]
  have budgetAt : copied (w.counter 10)=store (w 0) := by simp [ReferenceWorkspace.counter,copied]
  rw [inputAt] at readBound
  rw [budgetAt,←query] at countBound
  have bounded : clipped ≤ (store (w 0)).length := Nat.min_le_right _ _
  let K:=(store (w 0)).length+(store (w 1)).length+1
  have positive : 1 ≤ K := by omega
  have sourceBound : (store (w 0)).length ≤ K := by omega
  have square : K ≤ K^2 := by nlinarith only [positive]
  have cube : K ≤ K^3 := by nlinarith only [positive,square]
  refine ⟨_,?_,copying.sequence (countRun.sequence (readRun.sequence (clearing.sequence discarding)))⟩
  change _ ≤ 200*K^3
  change countTime ≤ 64*K^3 at countBound
  nlinarith only [countBound,readBound,bounded,positive,sourceBound,cube]
end Counting.StackMachine.DagUpdate
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Lexicographic
structure LexState where
  left : List Nat
  right : List Nat
  unresolved : Bool
  answer : Bool
def LexState.advance (value : LexState) : LexState :=
  match value.left,value.right with
  | [],_ => value
  | _::_,[] => ⟨[],[],false,if value.unresolved then false else value.answer⟩
  | a::as,b::bs => ⟨as,bs,value.unresolved && decide (a=b),
      if value.unresolved && !(decide (a=b)) then decide (a≤ b) else value.answer⟩
def LexState.Valid (value : LexState) : Prop := value.unresolved=true → value.answer=true
def LexState.finalValue (value : LexState) : Bool :=
  if value.unresolved then Executable.lexLE value.left value.right else value.answer
def LexState.encodedLength (value : LexState) : Nat :=
  (Encoding.sequence Encoding.natural value.left).length+
    (Encoding.sequence Encoding.natural value.right).length
end Counting.StackMachine.Lexicographic
end


