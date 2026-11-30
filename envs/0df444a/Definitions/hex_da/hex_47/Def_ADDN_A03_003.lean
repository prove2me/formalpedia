-- Prove2me | Definitions.hex_da.hex_47.Def_ADDN_A03_003
-- name    : ADDN_A03_003
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:14:12.582834+00:00
-- url     : https://prove2.me/theorems/da47f26f-31e0-5703-b62e-970e543530d8
-- title:
--   ADDN library part A03_003
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditPrefixChildLoop`, `Counting.StackAuditPrefixChildAll`, `Counting.AuditPrefixScanState`, `Counting.StackAuditPrefixRound`, `Counting.StackAuditPrefixRoundBounds`, `Counting.AuditPrefixRoundSpec`, `Counting.StackAuditPrefixCompleteLoop`, `Counting.StackAuditPrefixCompleteOutput`, `Counting.StackAuditPrefixCompleteActive`, `Counting.StackAuditPrefixCompleteGuard`, `Counting.StackAuditPrefixComplete`, `Counting.StackRationalProductCorrectness`, `Counting.StackRationalProductOutput`, `Counting.StackRationalProductComplete`, `Counting.StackRationalCall`, `Counting.StackRowScaleStep`, `Counting.StackRowScaleLoop`, `Counting.StackRowScaleHeader`, `Counting.StackRowScale`, `Counting.StackRowScaleBounds`, `Counting.StackRowScaleInput`, `Counting.MachineRowScale`, `Counting.StackGaussianRhsStep` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_001`, `Definitions.Def_ADDN_A02_004`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ae.hex_15.Def_ADDN_A02_001
import Definitions.hex_5c.hex_a8.Def_ADDN_A02_004
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
abbrev childLoop : Routine 50 := forEach 44 childItem
def childLoopResult (store : Store 50) (vista : Executable.Vista) (level start count : Nat)
    (present unique : Bool) (tailPresent tailUnique : List Bool) : Store 50 :=
  Function.update (Function.update (Function.update
    (childSelectedResult store present unique tailPresent tailUnique (childRange vista level start count))
      32 (start+count+1).bits) 36 (List.replicate count true++store 36)) 44 []
theorem childLoop_executes (store : Store 50) (vista : Executable.Vista)
    (start level : Nat) (bits : List Bool) (inside : start+bits.length≤ vista.nodes.size)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (indexAt : (store 36).length=start) (parentAt : store 32=(start+1).bits)
    (levelAt : store 41=level.bits) (childAt : store 30=(level+1).bits) (counter : store 44=bits)
    (present unique : Bool) (tailPresent tailUnique : List Bool)
    (presentAt : store 42=present::tailPresent) (uniqueAt : store 43=unique::tailUnique) :
    ∃ time ≤ bits.length*(1400000*((store 17).length+level.size+(level+1).size+1)^5+2)+1,
      Executes childLoop store time
        (childLoopResult store vista level start bits.length present unique tailPresent tailUnique) := by
  induction bits generalizing store start present unique with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (44:Fin 52) childItem store counter
    have final : childLoopResult store vista level start 0 present unique tailPresent tailUnique=store := by
      simp only [childLoopResult,childRange_zero,childSelectedResult,Bool.and_true,
        List.replicate_zero,List.nil_append,Nat.add_zero]
      rw [←presentAt,Function.update_eq_self,←uniqueAt,Function.update_eq_self,
        ←parentAt,Function.update_eq_self,Function.update_eq_self,←counter,Function.update_eq_self]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 44 bits
    have validIndex:start<vista.nodes.size := by simp only [List.length_cons] at inside;omega
    let index:Fin vista.nodes.size:=⟨start,validIndex⟩
    have consumedWork (r:Fin 52) (small:r.val<17) (different:r≠1) : consumed r=[] := by
      have n44:r≠44 := by intro same;subst r;norm_num at small
      simp [consumed,n44,work r small different]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=childItem_executes consumed vista index level
      accepted tail (by simp [consumed,status]) consumedWork
      (by simp [consumed,e18]) (by simp [consumed,e19]) (by simp [consumed,e28]) (by simp [consumed,e29])
      (by simp [consumed,e31]) (by simp [consumed,e33]) (by simp [consumed,e34]) (by simp [consumed,e35])
      suffix (by simp [consumed,source]) (by simp [consumed,nodeCount])
      (by simpa [consumed,index] using indexAt) (by simp [consumed,index,parentAt])
      (by simp [consumed,levelAt]) (by simp [consumed,childAt]) present unique tailPresent tailUnique
      (by simp [consumed,presentAt]) (by simp [consumed,uniqueAt])
    let predicates:=childPredicates vista level start
    let middle:=childItemResult consumed start present unique tailPresent tailUnique predicates
    have bodyResult : bodyFinish.store=middle := bodyStore
    have middleWork (r:Fin 52) (small:r.val<17) (different:r≠1) : middle r=[] := by
      have n32:r≠32 := by intro same;subst r;norm_num at small
      have n36:r≠36 := by intro same;subst r;norm_num at small
      have n42:r≠42 := by intro same;subst r;norm_num at small
      have n43:r≠43 := by intro same;subst r;norm_num at small
      simp [middle,childItemResult,childSelectedResult,n32,n36,n42,n43,consumedWork r small different]
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih middle (start+1)
      (by simp only [List.length_cons] at inside;omega)
      (by simp [middle,childItemResult,childSelectedResult,consumed,status]) middleWork
      (by simp [middle,childItemResult,childSelectedResult,consumed,e18])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e19])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e28])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e29])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e31])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e33])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e34])
      (by simp [middle,childItemResult,childSelectedResult,consumed,e35])
      (by simp [middle,childItemResult,childSelectedResult,consumed,source])
      (by simp [middle,childItemResult,childSelectedResult,consumed,nodeCount])
      (by simp [middle,childItemResult,consumed,indexAt])
      (by simp [middle,childItemResult])
      (by simp [middle,childItemResult,childSelectedResult,consumed,levelAt])
      (by simp [middle,childItemResult,childSelectedResult,consumed,childAt])
      (by simp [middle,childItemResult,childSelectedResult,consumed])
      (present && predicates.1) (unique && predicates.2)
      (by simp [middle,childItemResult,childSelectedResult])
      (by simp [middle,childItemResult,childSelectedResult])
    have first:=repeat_iteration (44:Fin 52) childItem store bit bits counter bodyTime bodyFinish bodyRun bodyHalt
    have final : childLoopResult middle vista level (start+1) bits.length
        (present && predicates.1) (unique && predicates.2) tailPresent tailUnique=
        childLoopResult store vista level start (bit::bits).length present unique tailPresent tailUnique := by
      funext r
      by_cases a:r=32 <;> by_cases b:r=36 <;> by_cases c:r=42 <;> by_cases d:r=43 <;> by_cases e:r=44 <;>
        simp [childLoopResult,childSelectedResult,middle,childItemResult,consumed,childRange_succ,predicates,
          a,b,c,d,e,Bool.and_assoc,List.replicate_succ',List.append_assoc,Nat.add_comm,Nat.add_left_comm]
    have tableSame : (middle 17).length=(store 17).length := by
      simp [middle,childItemResult,childSelectedResult,consumed]
    rw [tableSame] at tailBound
    let S:=(store 17).length+level.size+(level+1).size+1
    have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
    have nodesBound : vista.nodes.size≤(store 17).length := by
      rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
    have indexSize : (start+1).size≤(store 17).length :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have bodyLimit : bodyTime≤1400000*S^5 := by
      have base : (consumed 17).length+level.size+(level+1).size+(index.val+1).size+1≤2*S := by
        simp only [consumed,Function.update_of_ne (by decide : (17:Fin 52)≠44),index]
        dsimp only [S];omega
      have raised:=bodyBound.trans (Nat.mul_le_mul_left 41000 (Nat.pow_le_pow_left base 5))
      have power : 41000*(2*S)^5=1312000*S^5 := by ring
      rw [power] at raised
      omega
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · simp only [List.length_cons]
      change bodyTime+2+tailTime≤(bits.length+1)*(1400000*S^5+2)+1
      change tailTime≤ bits.length*(1400000*S^5+2)+1 at tailBound
      nlinarith only [bodyLimit,tailBound]
    · change Machine.run (step (forEach 44 childItem).program) (bodyTime+2+tailTime) ⟨0,store⟩=some tailFinish
      rw [Machine.run_add,first,Option.bind_some,bodyResult]
      exact tailRun
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
abbrev childAll : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 20 44 4))
  (sequence (pushBit 32 true)
    (sequence (pushBit 42 true)
      (sequence (pushBit 43 true)
        (sequence childLoop (sequence (clear 32) (clear 36))))))
theorem childAll_executes (store : Store 50) (vista : Executable.Vista)
    (level : Nat) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e32 : store 32=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (e36 : store 36=[]) (e44 : store 44=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (levelAt : store 41=level.bits) (childAt : store 30=(level+1).bits) :
    ∃ time ≤ 2000000*((store 17).length+level.size+(level+1).size+1)^6,
      Executes childAll store time
        (Function.update (Function.update store 42
          ((childRange vista level 0 vista.nodes.size).1::store 42)) 43
          ((childRange vista level 0 vista.nodes.size).2::store 43)) := by
  have a:=copy_executes 49 (20:Fin 52) 44 4 (by decide) (by decide) (by decide) store
    (work 4 (by decide) (by decide))
  rw [nodeCount,e44,List.append_nil,List.length_replicate] at a
  let copied:=Function.update store 44 (List.replicate vista.nodes.size true)
  have b:=pushBit_executes (32:Fin 52) true copied
  have empty32 : copied 32=[] := by simp [copied,e32]
  rw [empty32] at b
  let indexed:=Function.update copied 32 [true]
  have c:=pushBit_executes (42:Fin 52) true indexed
  let present:=Function.update indexed 42 (true::store 42)
  have presentAt : indexed 42=store 42 := by simp [indexed,copied]
  rw [presentAt] at c
  have d:=pushBit_executes (43:Fin 52) true present
  have uniqueAt : present 43=store 43 := by simp [present,indexed,copied]
  rw [uniqueAt] at d
  let ready:=Function.update present 43 (true::store 43)
  have readyWork (r:Fin 52) (small:r.val<17) (different:r≠1) : ready r=[] := by
    have n32:r≠32 := by intro same;subst r;norm_num at small
    have n42:r≠42 := by intro same;subst r;norm_num at small
    have n43:r≠43 := by intro same;subst r;norm_num at small
    have n44:r≠44 := by intro same;subst r;norm_num at small
    simp [ready,present,indexed,copied,n32,n42,n43,n44,work r small different]
  obtain ⟨loopTime,loopBound,e⟩:=childLoop_executes ready vista 0 level (List.replicate vista.nodes.size true)
    (by simp) accepted tail (by simp [ready,present,indexed,copied,status]) readyWork
    (by simp [ready,present,indexed,copied,e18]) (by simp [ready,present,indexed,copied,e19])
    (by simp [ready,present,indexed,copied,e28]) (by simp [ready,present,indexed,copied,e29])
    (by simp [ready,present,indexed,copied,e31]) (by simp [ready,present,indexed,copied,e33])
    (by simp [ready,present,indexed,copied,e34]) (by simp [ready,present,indexed,copied,e35])
    suffix (by simp [ready,present,indexed,copied,source])
    (by simp [ready,present,indexed,copied,nodeCount])
    (by simp [ready,present,indexed,copied,e36]) (by simp [ready,present,indexed,Nat.bits])
    (by simp [ready,present,indexed,copied,levelAt]) (by simp [ready,present,indexed,copied,childAt])
    (by simp [ready,present,indexed,copied]) true true (store 42) (store 43)
    (by simp [ready,present]) (by simp [ready])
  simp only [List.length_replicate] at e loopBound
  let scanned:=childLoopResult ready vista level 0 vista.nodes.size true true (store 42) (store 43)
  have f:=clear_executes (32:Fin 52) scanned
  have codeLength : (scanned 32).length=(vista.nodes.size+1).size := by
    simp [scanned,childLoopResult,Encoding.bits_length]
  rw [codeLength] at f
  let cleared:=Function.update scanned 32 []
  have g:=clear_executes (36:Fin 52) cleared
  have indexLength : (cleared 36).length=vista.nodes.size := by
    simp [cleared,scanned,childLoopResult,ready,present,indexed,copied,e36]
  rw [indexLength] at g
  have final : Function.update cleared 36 []=
      Function.update (Function.update store 42 ((childRange vista level 0 vista.nodes.size).1::store 42))
        43 ((childRange vista level 0 vista.nodes.size).2::store 43) := by
    funext r
    by_cases a:r=32 <;> by_cases b:r=36 <;> by_cases c:r=42 <;> by_cases d:r=43 <;> by_cases e:r=44 <;>
      simp [cleared,scanned,childLoopResult,childSelectedResult,ready,present,indexed,copied,a,b,c,d,e,e32,e36,e44]
  rw [final] at g
  have tableSame : (ready 17).length=(store 17).length := by simp [ready,present,indexed,copied]
  rw [tableSame] at loopBound
  let S:=(store 17).length+level.size+(level+1).size+1
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have nodeBound : vista.nodes.size≤(store 17).length := by
    rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
  have countBound : vista.nodes.size≤ S := by dsimp only [S];omega
  have codeBound : (vista.nodes.size+1).size≤ S := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp only [S];omega)
  have multiplied:=Nat.mul_le_mul_right (1400000*S^5+2) countBound
  have power : S*S^5=S^6 := by ring
  have linear : S≤ S^6:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^6:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change loopTime≤ vista.nodes.size*(1400000*S^5+2)+1 at loopBound
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence g)))))⟩
  change 5*vista.nodes.size+2+1+(1+1+(1+1+(1+1+(loopTime+1+
    (((vista.nodes.size+1).size+1)+1+(vista.nodes.size+1))))))≤2000000*S^6
  nlinarith only [loopBound,multiplied,power,linear,one,countBound,codeBound]
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
open Routine
def anchorCode (anchor : Option Nat) : Nat := anchor.map (·+1) |>.getD 0
theorem anchorCode_le {anchor : Option Nat} {level : Nat}
    (bound : ∀ value∈anchor,value≤ level) : anchorCode anchor≤ level+1 := by
  cases anchor with
  | none=>simp [anchorCode]
  | some value=>have := bound value rfl;simp [anchorCode];omega
def roundFile (vista : Executable.Vista) (leaders candidate last level : Nat)
    (remaining : List Bool) (accepted : Bool) (anchor : Option Nat) : Store 50 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (openingFile vista leaders candidate last accepted) 21 candidate.bits)
      30 (level+1).bits) 41 level.bits) 45 remaining) 46 (anchorCode anchor).bits) 1 [accepted]
theorem loopSeed_eq_roundFile (vista : Executable.Vista) (leaders candidate last : Nat) :
    loopSeed vista leaders candidate last=roundFile vista leaders candidate last 0
      (List.replicate last true) (rootAccepted vista candidate) none := by
  funext r
  fin_cases r <;> simp [loopSeed,roundFile,openingFile,tableFile,inputFile,anchorCode,Nat.bits]
def roundCheck (vista : Executable.Vista) (candidate level : Nat) : Bool :=
  decide ((Executable.levelNodes vista (level+1)).length≤ candidate) && childrenPresent vista level
def nextAnchor (vista : Executable.Vista) (level : Nat) (anchor : Option Nat) : Option Nat :=
  if Executable.flat vista (level+1) then some (level+1) else anchor
theorem nextAnchor_bound (vista : Executable.Vista) (level : Nat) (anchor : Option Nat)
    (bound : ∀ value∈anchor,value≤ level) :
    ∀ value∈nextAnchor vista level anchor,value≤ level+1 := by
  intro value member
  unfold nextAnchor at member
  split at member
  · cases member;omega
  · exact (bound value member).trans (Nat.le_succ _)
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
abbrev prefixRound : Routine 50 := sequence widthGuard
  (sequence childAll (sequence (mergeFlag 42 1) (sequence saveIfFlat advanceLevel)))
theorem prefixRound_executes (vista : Executable.Vista) (valid : vista.valid=true)
    (leaders candidate last level : Nat) (within : level≤(vista.node vista.bottom).level)
    (remaining : List Bool) (accepted : Bool) (anchor : Option Nat) :
    ∃ time ≤ 3000000*((Encoding.sequence Encoding.node vista.nodes.toList++
      Encoding.natural.encode vista.bottom).length+level.size+(level+1).size+
        candidate.size+(anchorCode anchor).size+1)^6,
      Executes prefixRound (roundFile vista leaders candidate last level remaining accepted anchor) time
        (roundFile vista leaders candidate last (level+1) remaining
          (accepted && roundCheck vista candidate level) (nextAnchor vista level anchor)) := by
  let initial:=roundFile vista leaders candidate last level remaining accepted anchor
  have initialWork (r:Fin 52) (small:r.val<17) (different:r≠1) : initial r=[] := by
    fin_cases r <;> simp_all [initial,roundFile,openingFile,tableFile,inputFile]
  obtain ⟨widthTime,widthBound,a⟩:=widthGuard_executes initial vista (level+1) candidate accepted []
    (by simp [initial,roundFile]) initialWork
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [initial,roundFile,openingFile,tableFile,inputFile])
    (Encoding.natural.encode vista.bottom) (by simp [initial,roundFile,openingFile,tableFile])
    (by simp [initial,roundFile,openingFile,tableFile])
    (by simp [initial,roundFile]) (by simp [initial,roundFile])
  let widthOK:=decide ((Executable.levelNodes vista (level+1)).length≤ candidate)
  let checked:=Function.update initial 1 [accepted && widthOK]
  have checkedWork (r:Fin 52) (small:r.val<17) (different:r≠1) : checked r=[] := by
    simp [checked,different,initialWork r small different]
  obtain ⟨childTime,childBound,b⟩:=childAll_executes checked vista level (accepted && widthOK) []
    (by simp [checked]) checkedWork
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile,inputFile])
    (Encoding.natural.encode vista.bottom) (by simp [checked,initial,roundFile,openingFile,tableFile])
    (by simp [checked,initial,roundFile,openingFile,tableFile])
    (by simp [checked,initial,roundFile]) (by simp [checked,initial,roundFile])
  have empty42 : checked 42=[] := by simp [checked,initial,roundFile,openingFile,tableFile,inputFile]
  have empty43 : checked 43=[] := by simp [checked,initial,roundFile,openingFile,tableFile,inputFile]
  rw [empty42,empty43,childRange_present,childRange_flat vista valid level within] at b
  let scanned:=Function.update (Function.update checked 42 [childrenPresent vista level])
    43 [Executable.flat vista (level+1)]
  have c:=mergeFlag_executes 42 1 (by decide) (by decide) (by decide) scanned
    (by simp [scanned,checked,initialWork]) (childrenPresent vista level) (accepted && widthOK) []
    (by simp [scanned]) (by simp [scanned,checked])
  let combined:=Function.update (Function.update scanned 42 []) 1
    [(accepted && widthOK) && childrenPresent vista level]
  obtain ⟨saveTime,saveBound,d⟩:=saveIfFlat_executes combined (level+1)
    (Executable.flat vista (level+1)) (by simp [combined,scanned,checked,initial,roundFile])
    (by simp [combined,scanned,checked,initialWork]) (by simp [combined,scanned,checked,initialWork])
    (by simp [combined,scanned])
  let saved:=Function.update (Function.update combined 43 []) 46
    (if Executable.flat vista (level+1) then (level+1+1).bits else combined 46)
  obtain ⟨advanceTime,advanceBound,e⟩:=advanceLevel_executes saved level
    (by simp [saved,combined,scanned,checked,initial,roundFile])
    (by simp [saved,combined,scanned,checked,initial,roundFile])
    (by simp [saved,combined,scanned,checked,initialWork])
    (by simp [saved,combined,scanned,checked,initialWork])
  have final : Function.update (Function.update saved 41 (level+1).bits) 30 (level+1+1).bits=
      roundFile vista leaders candidate last (level+1) remaining
        (accepted && roundCheck vista candidate level) (nextAnchor vista level anchor) := by
    funext r
    fin_cases r <;> simp [saved,combined,scanned,checked,initial,roundFile,openingFile,
      tableFile,inputFile,roundCheck,widthOK,Bool.and_assoc,nextAnchor,anchorCode]
    split <;> simp_all
  rw [final] at e
  let table:=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  have initialTable : initial 17=table := by simp [initial,roundFile,openingFile,tableFile,table]
  have checkedTable : checked 17=table := by simp [checked,initialTable]
  have oldAnchor : (combined 46).length=(anchorCode anchor).size := by
    simp [combined,scanned,checked,initial,roundFile,Encoding.bits_length]
  rw [initialTable] at widthBound
  rw [checkedTable] at childBound
  rw [oldAnchor] at saveBound
  let S:=table.length+level.size+(level+1).size+candidate.size+(anchorCode anchor).size+1
  have positive : 1≤ S := by dsimp only [S];omega
  have linear : S≤ S^6:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^6:=Nat.one_le_pow _ _ positive
  have widthLimit : widthTime≤31000*S^6:=widthBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [S];omega) 5).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have childLimit : childTime≤2000000*S^6:=childBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 6))
  have levelSize : level.size≤ S := by dsimp only [S];omega
  have childSize : (level+1).size≤ S := by dsimp only [S];omega
  have anchorSize : (anchorCode anchor).size≤ S := by dsimp only [S];omega
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  change widthTime+1+(childTime+1+(14+1+(saveTime+1+advanceTime)))≤3000000*S^6
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
theorem prefixRound_budget (vista : Executable.Vista) (leaders candidate last level : Nat)
    (before : level<last) (fits : last≤ vista.nodes.size) (anchor : Option Nat)
    (saved : ∀ value∈anchor,value≤ level) :
    3000000*((Encoding.sequence Encoding.node vista.nodes.toList++
      Encoding.natural.encode vista.bottom).length+level.size+(level+1).size+
        candidate.size+(anchorCode anchor).size+1)^6 ≤
      50000000000*((inputWord vista leaders candidate last).length+1)^6 := by
  have tableLength : (Encoding.sequence Encoding.node vista.nodes.toList++
      Encoding.natural.encode vista.bottom).length≤(Encoding.vista.encode vista).length := by
    change _≤(Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList++
      Encoding.natural.encode vista.bottom).length
    simp only [List.length_append];omega
  have nodes:=Encoding.vista_nodes_le_length vista
  have inputLength:=inputWord_length vista leaders candidate last
  have levelSize : level.size≤ level:=Nat.size_le.mpr Nat.lt_two_pow_self
  have nextSize : (level+1).size≤ level+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  have anchorSize : (anchorCode anchor).size≤ anchorCode anchor:=Nat.size_le.mpr Nat.lt_two_pow_self
  have anchorBound:=anchorCode_le saved
  have base : (Encoding.sequence Encoding.node vista.nodes.toList++
      Encoding.natural.encode vista.bottom).length+level.size+(level+1).size+
        candidate.size+(anchorCode anchor).size+1≤5*((inputWord vista leaders candidate last).length+1) := by omega
  have raised:=Nat.mul_le_mul_left 3000000 (Nat.pow_le_pow_left base 6)
  have factor : 3000000*(5*((inputWord vista leaders candidate last).length+1))^6=
      46875000000*((inputWord vista leaders candidate last).length+1)^6 := by ring
  rw [factor] at raised
  exact raised.trans (Nat.mul_le_mul_right _ (by decide))
theorem prefixRound_bounded (vista : Executable.Vista) (valid : vista.valid=true)
    (leaders candidate last level : Nat) (depth : last≤(vista.node vista.bottom).level)
    (before : level<last) (fits : last≤ vista.nodes.size)
    (remaining : List Bool) (accepted : Bool) (anchor : Option Nat)
    (saved : ∀ value∈anchor,value≤ level) :
    ∃ time ≤ 50000000000*((inputWord vista leaders candidate last).length+1)^6,
      Executes prefixRound (roundFile vista leaders candidate last level remaining accepted anchor) time
        (roundFile vista leaders candidate last (level+1) remaining
          (accepted && roundCheck vista candidate level) (nextAnchor vista level anchor)) := by
  obtain ⟨time,bound,run⟩:=prefixRound_executes vista valid leaders candidate last level (by omega)
    remaining accepted anchor
  exact ⟨time,bound.trans (prefixRound_budget vista leaders candidate last level before fits anchor saved),run⟩
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
def scanCheck (vista : Executable.Vista) (candidate start count : Nat) : Bool :=
  (List.range' start count).all (roundCheck vista candidate)
def scanAnchor (vista : Executable.Vista) (start count : Nat) (anchor : Option Nat) : Option Nat :=
  lastMatch (Executable.flat vista) anchor (List.range' (start+1) count)
@[simp] theorem scanCheck_zero (vista : Executable.Vista) (candidate start : Nat) :
    scanCheck vista candidate start 0=true := rfl
@[simp] theorem scanAnchor_zero (vista : Executable.Vista) (start : Nat) (anchor : Option Nat) :
    scanAnchor vista start 0 anchor=anchor := rfl
theorem scanCheck_succ (vista : Executable.Vista) (candidate start count : Nat) :
    scanCheck vista candidate start (count+1)=
      (roundCheck vista candidate start && scanCheck vista candidate (start+1) count) := by
  simp only [scanCheck,List.range'_succ,List.all_cons]
theorem scanAnchor_succ (vista : Executable.Vista) (start count : Nat) (anchor : Option Nat) :
    scanAnchor vista start (count+1) anchor=
      scanAnchor vista (start+1) count (nextAnchor vista start anchor) := by
  simp only [scanAnchor,List.range'_succ,lastMatch,List.foldl_cons,nextAnchor]
theorem prefixStatus_eq (vista : Executable.Vista) (candidate last : Nat) :
    (rootAccepted vista candidate && scanCheck vista candidate 0 last)=
      ((Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader) &&
        (List.range (last+1)).all (fun level=>decide ((Executable.levelNodes vista level).length≤ candidate)) &&
          (List.range last).all (childrenPresent vista)) := by
  have widths : (List.range (last+1)).all (fun level=>decide ((Executable.levelNodes vista level).length≤ candidate))=
      (decide ((Executable.levelNodes vista 0).length≤ candidate) &&
        (List.range last).all (fun level=>decide ((Executable.levelNodes vista (level+1)).length≤ candidate))) := by
    rw [List.range_eq_range',List.range'_succ]
    simp only [List.all_cons,List.range'_eq_map_range,List.all_map,Nat.zero_add,Nat.add_comm,
      Function.comp_def]
  rw [widths]
  apply Bool.eq_iff_iff.mpr
  simp [rootAccepted,scanCheck,←List.range_eq_range',roundCheck,List.all_eq_true,forall_and,and_assoc]
theorem countsPrefix_eq_scan (vista : Executable.Vista) (candidate last : Nat) :
    countsPrefix? vista candidate last=
      if rootAccepted vista candidate && scanCheck vista candidate 0 last then
        scanAnchor vista 0 last none else none := by
  have leader : (countRange vista .leader 0 0 0 vista.nodes.size=0) ↔
      ((Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader))=false := by
    have positive:=countRange_leader_positive vista 0 0
    cases seen:(Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader) with
    | false=>
      have zero : countRange vista .leader 0 0 0 vista.nodes.size=0 := by
        rw [seen] at positive
        simp only [Bool.false_eq_true,iff_false] at positive
        omega
      simp [zero]
    | true=>
      have nonzero : countRange vista .leader 0 0 0 vista.nodes.size≠0:=Nat.ne_of_gt (positive.mpr seen)
      simp [nonzero]
  have flatPred : countFlat vista=Executable.flat vista:=funext (countFlat_eq vista)
  rw [prefixStatus_eq]
  simp only [scanAnchor,Nat.zero_add,lastFlat_eq,countsPrefix?,countRange_full_level,flatPred,leader]
  cases (Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader) <;>
    cases (List.range (last+1)).all (fun level=>decide ((Executable.levelNodes vista level).length≤ candidate)) <;>
    cases (List.range last).all (childrenPresent vista) <;> rfl
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
abbrev completeLoop : Routine 50 := forEach 45 prefixRound
theorem scanAnchor_bound (vista : Executable.Vista) (start count : Nat) (anchor : Option Nat)
    (bound : ∀ value∈anchor,value ≤ start) :
    ∀ value∈scanAnchor vista start count anchor,value ≤ start+count := by
  induction count generalizing start anchor with
  | zero=>simpa only [scanAnchor_zero,Nat.add_zero] using bound
  | succ count ih=>
    rw [scanAnchor_succ]
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      ih (start+1) (nextAnchor vista start anchor) (nextAnchor_bound vista start anchor bound)
theorem completeLoop_executes (vista : Executable.Vista) (valid : vista.valid=true)
    (leaders candidate last start count : Nat)
    (depth : last≤(vista.node vista.bottom).level) (fits : last≤ vista.nodes.size)
    (within : start+count≤ last) (accepted : Bool) (anchor : Option Nat)
    (saved : ∀ value∈anchor,value ≤ start) :
    ∃ time ≤ count*(50000000000*((inputWord vista leaders candidate last).length+1)^6+2)+1,
      Executes completeLoop
        (roundFile vista leaders candidate last start (List.replicate count true) accepted anchor) time
        (roundFile vista leaders candidate last (start+count) []
          (accepted && scanCheck vista candidate start count) (scanAnchor vista start count anchor)) := by
  induction count generalizing start accepted anchor with
  | zero=>
    let store:=roundFile vista leaders candidate last start [] accepted anchor
    have empty : store 45=[] := by simp [store,roundFile]
    obtain ⟨run,halt⟩:=repeat_empty (45:Fin 52) prefixRound store empty
    refine ⟨1,by simp,⟨1,store⟩,run,halt,?_⟩
    simp [store]
  | succ count ih=>
    let store:=roundFile vista leaders candidate last start (List.replicate (count+1) true) accepted anchor
    let popped:=roundFile vista leaders candidate last start (List.replicate count true) accepted anchor
    have consumed : Function.update store 45 (List.replicate count true)=popped := by
      funext r
      by_cases r1:r=1 <;> by_cases r46:r=46 <;> by_cases r45:r=45 <;>
        simp [store,popped,roundFile,r1,r46,r45]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=
      prefixRound_bounded vista valid leaders candidate last start depth (by omega) fits
        (List.replicate count true) accepted anchor saved
    have first:=repeat_iteration (45:Fin 52) prefixRound store true (List.replicate count true)
      (by simp [store,roundFile,List.replicate_succ]) bodyTime bodyFinish
      (by rw [consumed];exact bodyRun) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih (start+1)
      (by omega) (accepted && roundCheck vista candidate start) (nextAnchor vista start anchor)
      (nextAnchor_bound vista start anchor saved)
    have final :
        roundFile vista leaders candidate last (start+1+count) []
          ((accepted && roundCheck vista candidate start) && scanCheck vista candidate (start+1) count)
          (scanAnchor vista (start+1) count (nextAnchor vista start anchor)) =
        roundFile vista leaders candidate last (start+(count+1)) []
          (accepted && scanCheck vista candidate start (count+1))
          (scanAnchor vista start (count+1) anchor) := by
      rw [scanCheck_succ,scanAnchor_succ,Bool.and_assoc]
      congr 1; omega
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · nlinarith only [bodyBound,tailBound]
    · rw [Machine.run_add,first,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
abbrev emitAnchor : Routine 50 := branchRoutine 1
  (frameRoutine 49 46 1 51) (sequence (clear 46) (pushBit 1 false))
theorem emitAnchor_executes (store : Store 50) (accepted : Bool) (anchor : Option Nat)
    (status : store 1=[accepted]) (saved : store 46=(anchorCode anchor).bits)
    (empty : store 51=[]) :
    ∃ time ≤ 5*(anchorCode anchor).size+5,
      Executes emitAnchor store time
        (Function.update (Function.update store 46 []) 1
          (Encoding.optionalNatural.encode (if accepted then anchor else none))) := by
  let consumed:=Function.update store 1 []
  cases accepted with
  | false=>
    have a:=clear_executes (46:Fin 52) consumed
    have source : consumed 46=(anchorCode anchor).bits := by simp [consumed,saved]
    rw [source,Encoding.bits_length] at a
    let erased:=Function.update consumed 46 []
    have b:=pushBit_executes (1:Fin 52) false erased
    have output : erased 1=[] := by simp [erased,consumed]
    rw [output] at b
    have branch:=branch_executes_false (1:Fin 52) (frameRoutine 49 46 1 51)
      (sequence (clear 46) (pushBit 1 false)) store _ [] _ status (a.sequence b)
    have final : Function.update erased 1 [false]=
        Function.update (Function.update store 46 []) 1 (Encoding.optionalNatural.encode none) := by
      funext r
      by_cases r1:r=1 <;> by_cases r46:r=46 <;>
        simp [erased,consumed,r1,r46,Encoding.optionalNatural,Encoding.transport,
          Encoding.natural,Encoding.frame,Nat.bits]
    rw [final] at branch
    exact ⟨_,by omega,branch⟩
  | true=>
    have a:=frame_executes_updates 49 (46:Fin 52) 1 51
      (by decide) (by decide) (by decide) consumed (by simp [consumed,empty])
    have source : consumed 46=(anchorCode anchor).bits := by simp [consumed,saved]
    have target : consumed 1=[] := by simp [consumed]
    rw [source,target,List.append_nil,Encoding.bits_length] at a
    have branch:=branch_executes_true (1:Fin 52) (frameRoutine 49 46 1 51)
      (sequence (clear 46) (pushBit 1 false)) store _ [] _ status a
    have final : Function.update (Function.update consumed 46 []) 1
        (Encoding.frame (anchorCode anchor).bits)=
        Function.update (Function.update store 46 []) 1 (Encoding.optionalNatural.encode anchor) := by
      funext r
      by_cases r1:r=1 <;> by_cases r46:r=46 <;>
        simp [consumed,r1,r46,Encoding.optionalNatural,Encoding.transport,Encoding.natural,anchorCode]
    rw [final] at branch
    exact ⟨_,by omega,branch⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev completeActive : Routine 50 := sequence prepareActive (sequence completeLoop emitAnchor)
theorem completeActive_executes (vista : Executable.Vista) (leaders candidate last : Nat)
    (valid : vista.valid=true) (depth : last≤(vista.node vista.bottom).level)
    (fits : last≤ vista.nodes.size) :
    ∃ time output,time ≤ 60000000000*((inputWord vista leaders candidate last).length+1)^7 ∧
      Executes completeActive (openingFile vista leaders candidate last true) time output ∧
      output 1=Encoding.optionalNatural.encode (countsPrefix? vista candidate last) := by
  obtain ⟨prepareTime,prepareBound,a⟩:=prepareActive_executes vista leaders candidate last fits
  rw [loopSeed_eq_roundFile] at a
  obtain ⟨loopTime,loopBound,b⟩:=completeLoop_executes vista valid leaders candidate last 0 last depth fits
    (by omega) (rootAccepted vista candidate) none (by simp)
  simp only [Nat.zero_add] at b
  let status:=rootAccepted vista candidate && scanCheck vista candidate 0 last
  let anchor:=scanAnchor vista 0 last none
  let scanned:=roundFile vista leaders candidate last last [] status anchor
  obtain ⟨emitTime,emitBound,c⟩:=emitAnchor_executes scanned status anchor
    (by simp [scanned,roundFile]) (by simp [scanned,roundFile])
    (by simp [scanned,roundFile,openingFile,tableFile,inputFile])
  let output:=Function.update (Function.update scanned 46 []) 1
    (Encoding.optionalNatural.encode (if status then anchor else none))
  refine ⟨_,output,?_,a.sequence (b.sequence c),?_⟩
  · let L:=(inputWord vista leaders candidate last).length+1
    have positive : 1≤ L := by dsimp only [L];omega
    have nodes:=Encoding.vista_nodes_le_length vista
    have inputSize:=inputWord_length vista leaders candidate last
    have lastBound : last≤ L := by dsimp only [L];omega
    have boundAnchor : ∀ value∈anchor,value≤ last := by
      simpa only [anchor,Nat.zero_add] using scanAnchor_bound vista 0 last none (by simp)
    have code:=anchorCode_le boundAnchor
    have codeSize : (anchorCode anchor).size≤ anchorCode anchor:=Nat.size_le.mpr Nat.lt_two_pow_self
    have anchorBits : (anchorCode anchor).size≤ L+1 := by omega
    have loopScaled:=Nat.mul_le_mul_right (50000000000*L^6+2) lastBound
    have power : L*L^6=L^7 := by ring
    have fifth : L^5≤ L^7:=Nat.pow_le_pow_right positive (by decide)
    have linear : L≤ L^7:=Nat.le_self_pow (by decide) _
    have one : 1≤ L^7:=Nat.one_le_pow _ _ positive
    change prepareTime≤60000*L^5 at prepareBound
    change loopTime≤ last*(50000000000*L^6+2)+1 at loopBound
    change prepareTime+1+(loopTime+1+emitTime)≤60000000000*L^7
    nlinarith only [prepareBound,loopBound,loopScaled,power,fifth,linear,one,emitBound,anchorBits]
  · simp only [output,Function.update_self]
    rw [countsPrefix_eq_scan]
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev resumeActive : Routine 50 := sequence (pushBit 1 true) completeActive
abbrev completeRaw : Routine 50 := sequence opening
  (branchRoutine 1 resumeActive (pushBit 1 false))
theorem completeRaw_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time output,time ≤ 61000000000*((inputWord vista leaders candidate last).length+1)^7 ∧
      Executes completeRaw (inputStore 50 (inputWord vista leaders candidate last)) time output ∧
      output 1=Encoding.optionalNatural.encode (Executable.auditPrefix? vista leaders candidate last) := by
  obtain ⟨openingTime,openingBound,a⟩:=opening_executes vista leaders candidate last
  let L:=(inputWord vista leaders candidate last).length+1
  have positive : 1≤ L := by dsimp only [L];omega
  have one : 1≤ L^7:=Nat.one_le_pow _ _ positive
  have openingLimit : openingTime≤230000000*L^7:=openingBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by decide)))
  cases acceptedEq:openingAccepted vista leaders candidate last with
  | false=>
    rw [acceptedEq] at a
    let opened:=openingFile vista leaders candidate last false
    let consumed:=Function.update opened 1 []
    have status : opened 1=[false] := by simp [opened,openingFile]
    have rejected:=pushBit_executes (1:Fin 52) false consumed
    have restored : Function.update consumed 1 (false::consumed 1)=opened := by
      simp only [consumed,Function.update_self,Function.update_idem]
      rw [←status,Function.update_eq_self]
    rw [restored] at rejected
    have branch:=branch_executes_false (1:Fin 52) resumeActive (pushBit 1 false)
      opened opened [] 1 status rejected
    refine ⟨_,opened,?_,a.sequence branch,?_⟩
    · change openingTime+1+(1+1)≤61000000000*L^7
      omega
    · rw [auditPrefix_eq_counts,acceptedEq]
      exact status
  | true=>
    rw [acceptedEq] at a
    obtain ⟨valid,_,_,_,depth,fit⟩:=openingAccepted_bounds vista leaders candidate last acceptedEq
    obtain ⟨activeTime,output,activeBound,b,result⟩:=completeActive_executes vista leaders candidate last
      valid depth (by omega)
    let opened:=openingFile vista leaders candidate last true
    let consumed:=Function.update opened 1 []
    have status : opened 1=[true] := by simp [opened,openingFile]
    have pushed:=pushBit_executes (1:Fin 52) true consumed
    have restored : Function.update consumed 1 (true::consumed 1)=opened := by
      simp only [consumed,Function.update_self,Function.update_idem]
      rw [←status,Function.update_eq_self]
    rw [restored] at pushed
    have branch:=branch_executes_true (1:Fin 52) resumeActive (pushBit 1 false)
      opened output [] _ status (pushed.sequence b)
    refine ⟨_,output,?_,a.sequence branch,?_⟩
    · change activeTime≤60000000000*L^7 at activeBound
      change openingTime+1+(1+(1+1+activeTime))≤61000000000*L^7
      omega
    · rw [auditPrefix_eq_counts,acceptedEq]
      exact result
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev complete : Routine 50 := isolate completeRaw
def completeCoefficient : Nat := 3300000000000
theorem complete_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time ≤ completeCoefficient*((inputWord vista leaders candidate last).length+1)^7,
      Executes complete (inputStore 50 (inputWord vista leaders candidate last)) time
        (outputStore 50 (Encoding.optionalNatural.encode
          (Executable.auditPrefix? vista leaders candidate last))) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders candidate last
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have ran' : Machine.run (step completeRaw.program) rawTime
      (initial completeRaw.program (inputWord vista leaders candidate last))=some finish := ran
  have growth:=run_dataLength (initial completeRaw.program (inputWord vista leaders candidate last))
    finish rawTime ran'
  rw [initial_dataLength] at growth
  have registerBound (r : Fin 52) :
      (rawOutput r).length≤(inputWord vista leaders candidate last).length+rawTime := by
    rw [←stored]
    have part : (finish.store r).length≤ finish.dataLength :=
      Finset.single_le_sum (f:=fun i=>(finish.store i).length)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ r)
    exact part.trans growth
  obtain ⟨clearTime,clearBound,clean⟩:=clearRegisters_executes (workRegisters 50)
    rawOutput ((inputWord vista leaders candidate last).length+rawTime) registerBound
  have final : clearedStore (workRegisters 50) rawOutput=
      outputStore 50 (Encoding.optionalNatural.encode (Executable.auditPrefix? vista leaders candidate last)) := by
    funext r
    by_cases output:r=1
    · subst r
      simpa [clearedStore,workRegisters,outputStore] using result
    · simp [clearedStore,workRegisters,outputStore,output]
  rw [final] at clean
  have raw : Executes completeRaw (inputStore 50 (inputWord vista leaders candidate last)) rawTime rawOutput :=
    ⟨finish,ran,halted,stored⟩
  refine ⟨_,?_,raw.sequence clean⟩
  have workCount : (workRegisters 50).length≤52 := by
    exact (List.length_filter_le _ _).trans_eq (by simp)
  have cleanup:=clearBound.trans
    (Nat.mul_le_mul_right ((inputWord vista leaders candidate last).length+rawTime+2) workCount)
  let L:=(inputWord vista leaders candidate last).length+1
  have linear : L≤ L^7:=Nat.le_self_pow (by decide) _
  have one : 1≤ L^7:=Nat.one_le_pow _ _ (by dsimp only [L];omega)
  change rawTime≤61000000000*L^7 at rawBound
  change rawTime+1+clearTime≤3300000000000*L^7
  dsimp only [L] at linear one rawBound ⊢
  omega
theorem complete_halts (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time finish,time≤ completeCoefficient*((inputWord vista leaders candidate last).length+1)^7 ∧
      HaltsAt complete.program (inputWord vista leaders candidate last) time finish ∧
      finish.store 1=Encoding.optionalNatural.encode (Executable.auditPrefix? vista leaders candidate last) := by
  obtain ⟨time,bound,finish,ran,halted,stored⟩:=complete_executes vista leaders candidate last
  exact ⟨time,finish,bound,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Product
open Routine
set_option maxHeartbeats 200000
theorem normalized_executes (c d numerator denominator sign : List Bool) :
    ∃ time ≤ 1400000*(numerator.length+denominator.length+1)^3,
      Executes normalized (file [] [] c d [] [] numerator denominator sign []) time
        (file (reducedMagnitude (Encoding.value numerator) (Encoding.value denominator)).bits
          (reducedDenominator (Encoding.value numerator) (Encoding.value denominator)).bits
          c d [] [] numerator denominator sign (Nat.gcd (Encoding.value numerator) (Encoding.value denominator)).bits) := by
  obtain ⟨time,bounded,ran⟩ := normalization_executes numerator denominator sign
  have restricted : (file [] [] c d [] [] numerator denominator sign []) ∘ normalizeRoles =
      RationalArithmetic.file numerator denominator [] [] [] sign := by
    funext r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles]
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame normalizationRoutine normalizeRoles _ _ _ _ time restricted _ _ ran
  · intro source; fin_cases source <;> simp [file,RationalArithmetic.file,normalizeRoles]
  · intro r outside
    fin_cases r
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 4 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
theorem product_executes (a b c d : List Bool) (sa sc : Bool) :
    ∃ time ≤ 2000000*(a.length+b.length+c.length+d.length+1)^3,
      Executes productRoutine (file a b c d [sa] [sc] [] [] [] []) time
        (file (reducedMagnitude (Encoding.value a*Encoding.value c) (Encoding.value b*Encoding.value d)).bits
          (reducedDenominator (Encoding.value a*Encoding.value c) (Encoding.value b*Encoding.value d)).bits
          c d [] [] (Encoding.value a*Encoding.value c).bits (Encoding.value b*Encoding.value d).bits
          [xor sa sc] (Nat.gcd (Encoding.value a*Encoding.value c) (Encoding.value b*Encoding.value d)).bits) := by
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepare_executes a b c d sa sc
  obtain ⟨normalTime,normalBound,normalRan⟩ := normalized_executes c d
    (Encoding.value a*Encoding.value c).bits (Encoding.value b*Encoding.value d).bits [xor sa sc]
  rw [Encoding.value_bits,Encoding.value_bits] at normalRan
  refine ⟨_,?_,prepared.sequence normalRan⟩
  have aBound := NaturalCall.product_bits_length a c
  have bBound := NaturalCall.product_bits_length b d
  have normPower := Nat.pow_le_pow_left
    (show (Encoding.value a*Encoding.value c).bits.length+(Encoding.value b*Encoding.value d).bits.length+1 ≤
      a.length+b.length+c.length+d.length+1 by omega) 3
  have positive := Nat.one_le_pow' 3 (a.length+b.length+c.length+d.length)
  omega
theorem signed_mul (sa sc : Bool) (a c : Nat) :
    Encoding.signedValue (xor sa sc) (a*c) = Encoding.signedValue sa a*Encoding.signedValue sc c := by
  cases sa <;> cases sc <;> simp [Encoding.signedValue]
theorem product_spec (sa sc : Bool) (a b c d : Nat) :
    mkRat (Encoding.signedValue (xor sa sc) (a*c)) (b*d) =
      mkRat (Encoding.signedValue sa a) b * mkRat (Encoding.signedValue sc c) d := by
  rw [Rat.mkRat_mul_mkRat,signed_mul]
theorem product_encoding (sa sc : Bool) (a b c d : Nat) :
    Encoding.integer.encode (Encoding.signedValue (xor sa sc) (reducedMagnitude (a*c) (b*d)))++
      Encoding.natural.encode (reducedDenominator (a*c) (b*d)) =
    Encoding.rational.encode (mkRat (Encoding.signedValue sa a) b * mkRat (Encoding.signedValue sc c) d) := by
  rw [← product_spec, rational_encode_reduced]
end Counting.StackMachine.RationalArithmetic.Product
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Product
open Routine
abbrev formatRoutine : Routine 18 := relocate formatNormalized normalizeRoles
abbrev outputRoutine : Routine 18 := sequence formatRoutine (move 17 7 1 10)
theorem output_executes (c d numerator denominator common : List Bool) (magnitude divisor : Nat) (sign : Bool) :
    ∃ time ≤ denominator.length+17*magnitude.bits.length+17*divisor.bits.length+51,
      Executes outputRoutine (file magnitude.bits divisor.bits c d [] [] numerator denominator [sign] common) time
        (file [] (Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor)
          c d [] [] numerator [] [] common) := by
  obtain ⟨formatTime,formatBound,formatted⟩ := formatNormalized_executes numerator denominator common magnitude divisor sign
  have restricted : (file magnitude.bits divisor.bits c d [] [] numerator denominator [sign] common) ∘ normalizeRoles =
      RationalArithmetic.file numerator denominator common magnitude.bits divisor.bits [sign] := by
    funext r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles]
  let encoded := Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor
  have localRan : Executes formatRoutine (file magnitude.bits divisor.bits c d [] [] numerator denominator [sign] common)
      formatTime (file [] [] c d [] [] numerator encoded [] common) := by
    apply relocate_executes_frame formatNormalized normalizeRoles _ _ _ _ formatTime restricted _ _ formatted
    · intro r; fin_cases r <;> simp [file,RationalArithmetic.file,normalizeRoles,encoded]
    · intro r outside
      fin_cases r
      · exact False.elim (outside 3 rfl)
      · exact False.elim (outside 4 rfl)
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 1 rfl)
      · exact False.elim (outside 5 rfl)
      all_goals simp [file]
  have moved := move_executes 17 7 1 10 (by decide) (by decide) (by decide)
    (file [] [] c d [] [] numerator encoded [] common) rfl
  have result : Function.update (Function.update (file [] [] c d [] [] numerator encoded [] common) 1 (encoded++[])) 7 [] =
      file [] encoded c d [] [] numerator [] [] common := by
    funext r; fin_cases r <;> simp [file]
  change Executes (move 17 7 1 10) _ (6*encoded.length+4)
    (Function.update (Function.update (file [] [] c d [] [] numerator encoded [] common) 1 (encoded++[])) 7 []) at moved
  rw [result] at moved
  refine ⟨_,?_,localRan.sequence moved⟩
  have encodedLen : encoded.length = 2*magnitude.bits.length+2*divisor.bits.length+3 := by
    simp [encoded,Encoding.integer_length,Encoding.natural_length,Signed.signed_natAbs,Encoding.bits_length]
    omega
  rw [encodedLen]
  omega
end Counting.StackMachine.RationalArithmetic.Product
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Product
open Routine
def parserRoles : Fin 9 ↪ Fin 20 := ⟨![0,1,2,3,4,5,6,7,8],by decide⟩
abbrev parser : Routine 18 := relocate Pair.parser parserRoles
abbrev completeProduct : Routine 18 := sequence parser (sequence productRoutine outputRoutine)
def productFunction (input : List Bool) : List Bool := Encoding.rational.encode (Pair.firstValue input*Pair.secondValue input)
theorem parser_executes (input : List Bool) :
    ∃ time ≤ 19*input.length+46,
      Executes parser (file input [] [] [] [] [] [] [] [] []) time
        (file (Pair.first input).first (Pair.first input).second (Pair.second input).first (Pair.second input).second
          [Pair.firstSign input] [Pair.secondSign input] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := Pair.parser_executes input
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Pair.parser parserRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,Pair.file,parserRoles]
  · intro r; fin_cases r <;> simp [file,Pair.file,Pair.result,parserRoles]
  · intro r outside
    fin_cases r
    · exact False.elim (outside 0 rfl)
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    · exact False.elim (outside 3 rfl)
    · exact False.elim (outside 4 rfl)
    · exact False.elim (outside 5 rfl)
    all_goals simp [file]
theorem product_computes : ComputesIn completeProduct.program productFunction (Complexity.polynomial 3000000 3) := by
  intro input
  let a := (Pair.first input).first
  let b := (Pair.first input).second
  let c := (Pair.second input).first
  let d := (Pair.second input).second
  let sa := Pair.firstSign input
  let sc := Pair.secondSign input
  let numerator := Encoding.value a*Encoding.value c
  let denominator := Encoding.value b*Encoding.value d
  let magnitude := reducedMagnitude numerator denominator
  let divisor := reducedDenominator numerator denominator
  obtain ⟨parseTime,parseBound,parsedRun⟩ := parser_executes input
  obtain ⟨coreTime,coreBound,coreRan⟩ := product_executes a b c d sa sc
  obtain ⟨outputTime,outputBound,outputRan⟩ := output_executes c d numerator.bits denominator.bits
    (Nat.gcd numerator denominator).bits magnitude divisor (xor sa sc)
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (coreRan.sequence outputRan)
  refine ⟨parseTime+1+(coreTime+1+outputTime),finish,?_,⟨?_,halted⟩,?_⟩
  · have lengths := Pair.parsed_lengths input
    change a.length+b.length+c.length+d.length+_ ≤ input.length at lengths
    have nbits := NaturalCall.product_bits_length a c
    have dbits := NaturalCall.product_bits_length b d
    change numerator.bits.length ≤ a.length+c.length at nbits
    change denominator.bits.length ≤ b.length+d.length at dbits
    have mbits := reducedMagnitude_size numerator denominator
    have vbits := reducedDenominator_size numerator denominator
    rw [← Encoding.bits_length,← Encoding.bits_length] at mbits vbits
    change magnitude.bits.length ≤ numerator.bits.length at mbits
    change divisor.bits.length ≤ denominator.bits.length+1 at vbits
    have power := Nat.pow_le_pow_left (show a.length+b.length+c.length+d.length+1 ≤ input.length+1 by omega) 3
    have linear : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change _ ≤ 3000000*(input.length+1)^3
    omega
  · have start : initial completeProduct.program input = ⟨0,file input [] [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.integer.encode (Encoding.signedValue (xor sa sc) magnitude)++Encoding.natural.encode divisor = _
    exact product_encoding sa sc (Encoding.value a) (Encoding.value b) (Encoding.value c) (Encoding.value d)
theorem productFunction_rationals (a b : Rat) :
    productFunction ((Encoding.product Encoding.rational Encoding.rational).encode (a,b)) = Encoding.rational.encode (a*b) := by
  simp only [productFunction,(Pair.values_rationals a b).1,(Pair.values_rationals a b).2]
end Counting.StackMachine.RationalArithmetic.Product
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalCall
open Routine
def file (first second output input encoded : List Bool) : Fin 24 → List Bool :=
  ![first,second,output,[],input,encoded,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def addresses : Fin 20 ↪ Fin 24 := ⟨fun r => ⟨r.val+4,by omega⟩,
  by intro a b equal; apply Fin.ext; have := congrArg (fun r : Fin 24 => r.val) equal; dsimp at this; omega⟩
abbrev prepare : Routine 22 := sequence
  (ofProgram (ListPrograms.copyProgram 21 1 4 3))
  (ofProgram (ListPrograms.copyProgram 21 0 4 3))
abbrev multiplication : Routine 22 := sequence prepare
  (sequence (relocate (isolate RationalArithmetic.Product.completeProduct) addresses) (move 21 5 2 3))
theorem prepare_executes (first second : List Bool) :
    Executes prepare (file first second [] [] []) (5*second.length+2+1+(5*first.length+2))
      (file first second [] (first++second) []) := by
  have secondRan := copy_executes 21 1 4 3 (by decide) (by decide) (by decide) (file first second [] [] []) rfl
  have secondStore : Function.update (file first second [] [] []) 4 (second++[]) = file first second [] second [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*second.length+2) (Function.update (file first second [] [] []) 4 (second++[])) at secondRan
  rw [secondStore] at secondRan
  have firstRan := copy_executes 21 0 4 3 (by decide) (by decide) (by decide) (file first second [] second []) rfl
  have firstStore : Function.update (file first second [] second []) 4 (first++second) = file first second [] (first++second) [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*first.length+2) (Function.update (file first second [] second []) 4 (first++second)) at firstRan
  rw [firstStore] at firstRan
  exact secondRan.sequence firstRan
theorem multiplication_executes (first second : List Bool) :
    ∃ time ≤ 90000000*(first.length+second.length+1)^3,
      Executes multiplication (file first second [] [] []) time
        (file first second (RationalArithmetic.Product.productFunction (first++second)) [] []) := by
  let input := first++second
  let value := RationalArithmetic.Product.productFunction input
  have prepared := prepare_executes first second
  obtain ⟨time,bounded,ran⟩ := isolate_executes RationalArithmetic.Product.completeProduct
    RationalArithmetic.Product.productFunction (Complexity.polynomial 3000000 3)
    RationalArithmetic.Product.product_computes input
  have restricted : (file first second [] input []) ∘ addresses = inputStore 18 input := by
    funext r; fin_cases r <;> simp [file,addresses,inputStore]
  have called : Executes (relocate (isolate RationalArithmetic.Product.completeProduct) addresses)
      (file first second [] input []) time (file first second [] [] value) := by
    apply relocate_executes_frame (isolate RationalArithmetic.Product.completeProduct) addresses _ _ _ _ time restricted _ _ ran
    · intro r; fin_cases r <;> simp [file,addresses,outputStore,value]
    · intro r outside
      fin_cases r
      · simp [file]
      · simp [file]
      · simp [file]
      · simp [file]
      · exact False.elim (outside 0 rfl)
      · exact False.elim (outside 1 rfl)
      all_goals simp [file]
  have moved := move_executes 21 5 2 3 (by decide) (by decide) (by decide) (file first second [] [] value) rfl
  have movedStore : Function.update (Function.update (file first second [] [] value) 2 (value++[])) 5 [] =
      file first second value [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*value.length+4)
    (Function.update (Function.update (file first second [] [] value) 2 (value++[])) 5 []) at moved
  rw [movedStore] at moved
  refine ⟨_,?_,prepared.sequence (called.sequence moved)⟩
  have resultBound := computed_length_le RationalArithmetic.Product.completeProduct
    RationalArithmetic.Product.productFunction (Complexity.polynomial 3000000 3)
    RationalArithmetic.Product.product_computes input
  change value.length ≤ input.length+3000000*(input.length+1)^3 at resultBound
  change time ≤ 21*(3000000*(input.length+1)^3+input.length+3) at bounded
  have inputLen : input.length=first.length+second.length := List.length_append
  rw [inputLen] at bounded resultBound
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (first.length+second.length)
    have product := Nat.mul_le_mul_left (first.length+second.length+1) square
    nlinarith
  omega
theorem multiplication_rationals (first second : Rat) :
    ∃ time ≤ 90000000*((Encoding.rational.encode first).length+(Encoding.rational.encode second).length+1)^3,
      Executes multiplication (file (Encoding.rational.encode first) (Encoding.rational.encode second) [] [] []) time
        (file (Encoding.rational.encode first) (Encoding.rational.encode second) (Encoding.rational.encode (first*second)) [] []) := by
  obtain ⟨time,bounded,ran⟩ := multiplication_executes (Encoding.rational.encode first) (Encoding.rational.encode second)
  have same := RationalArithmetic.Product.productFunction_rationals first second
  change RationalArithmetic.Product.productFunction (Encoding.rational.encode first++Encoding.rational.encode second) = _ at same
  rw [same] at ran
  exact ⟨time,bounded,ran⟩
end Counting.StackMachine.RationalCall
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine EncodingPrograms
def file (factor input reversed counter item product header status framed : List Bool) : Fin 32 → List Bool :=
  ![factor,input,reversed,counter,item,product,header,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],status,framed,[],[]]
def callRoles : Fin 24 ↪ Fin 32 := ⟨![0,4,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27],by decide⟩
abbrev readItem : Routine 30 := ofProgram (unframeProgram 29 1 4 7)
abbrev multiplyItem : Routine 30 := relocate RationalCall.multiplication callRoles
abbrev emitItem : Routine 30 := sequence (frameRoutine 29 5 29 7)
  (ofProgram (ListPrograms.reverseProgram 30 29 2))
abbrev body : Routine 30 := sequence readItem
  (sequence multiplyItem (sequence (clear 4) emitItem))
theorem readItem_executes (factor payload suffix reversed counter header status : List Bool) :
    Executes readItem (file factor (Encoding.frame payload++suffix) reversed counter [] [] header status [])
      (5*payload.length+2) (file factor suffix reversed counter payload [] header status []) := by
  let base := file factor (Encoding.frame payload++suffix) reversed counter [] [] header status []
  have start : unframeConfig 29 1 4 7 0 base (Encoding.frame payload++suffix) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 29 1 4 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 32 => _) = base
    funext r; fin_cases r <;> simp [base,file]
  have ran := unframe_frames 29 1 4 7 (by decide) (by decide) (by decide) base payload suffix []
  rw [start] at ran
  refine ⟨unframeConfig 29 1 4 7 7 base suffix (payload++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
  change (fun r : Fin 32 => _) = _
  funext r; fin_cases r <;> simp [unframeConfig,base,file]
theorem multiplyItem_executes (factor input reversed counter item header status : List Bool) :
    ∃ time ≤ 90000000*(factor.length+item.length+1)^3,
      Executes multiplyItem (file factor input reversed counter item [] header status []) time
        (file factor input reversed counter item (RationalArithmetic.Product.productFunction (factor++item)) header status []) := by
  obtain ⟨time,bounded,ran⟩ := RationalCall.multiplication_executes factor item
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RationalCall.multiplication callRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RationalCall.file,callRoles]
  · intro r; fin_cases r <;> simp [file,RationalCall.file,callRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · exact False.elim (outside 2 rfl)
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
    · simp [file]
theorem emitItem_executes (factor input reversed counter header status product : List Bool) :
    Executes emitItem (file factor input reversed counter [] product header status [])
      (9*product.length+8)
      (file factor input ((Encoding.frame product).reverse++reversed) counter [] [] header status []) := by
  have framed := frame_executes_updates 29 5 29 7 (by decide) (by decide) (by decide)
    (file factor input reversed counter [] product header status []) rfl
  have frameStore : Function.update (Function.update (file factor input reversed counter [] product header status []) 5 [])
      29 (Encoding.frame product++[]) = file factor input reversed counter [] [] header status (Encoding.frame product) := by
    funext r; fin_cases r <;> simp [file]
  change Executes (frameRoutine 29 5 29 7) _ (5*product.length+4)
    (Function.update (Function.update (file factor input reversed counter [] product header status []) 5 [])
      29 (Encoding.frame product++[])) at framed
  rw [frameStore] at framed
  have reversedRun := reverse_executes 30 29 2 (by decide)
    (file factor input reversed counter [] [] header status (Encoding.frame product))
  have reverseStore : Function.update (Function.update (file factor input reversed counter [] [] header status (Encoding.frame product)) 29 [])
      2 ((Encoding.frame product).reverse++reversed) =
      file factor input ((Encoding.frame product).reverse++reversed) counter [] [] header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (2*(Encoding.frame product).length+1)
    (Function.update (Function.update (file factor input reversed counter [] [] header status (Encoding.frame product)) 29 [])
      2 ((Encoding.frame product).reverse++reversed)) at reversedRun
  rw [reverseStore] at reversedRun
  convert framed.sequence reversedRun using 1
  rw [Encoding.frame_length]
  omega
theorem body_executes (factor item suffix reversed counter header status : List Bool) :
    ∃ time ≤ 150000000*(factor.length+item.length+1)^3,
      Executes body (file factor (Encoding.frame item++suffix) reversed counter [] [] header status []) time
        (file factor suffix
          ((Encoding.frame (RationalArithmetic.Product.productFunction (factor++item))).reverse++reversed)
          counter [] [] header status []) := by
  let product := RationalArithmetic.Product.productFunction (factor++item)
  have parsedRun := readItem_executes factor item suffix reversed counter header status
  obtain ⟨callTime,callBound,called⟩ := multiplyItem_executes factor suffix reversed counter item header status
  have cleared := clear_executes (registers := 30) 4 (file factor suffix reversed counter item product header status [])
  have clearedStore : Function.update (file factor suffix reversed counter item product header status []) 4 [] =
      file factor suffix reversed counter [] product header status [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 4) _ (item.length+1)
    (Function.update (file factor suffix reversed counter item product header status []) 4 []) at cleared
  rw [clearedStore] at cleared
  have emitted := emitItem_executes factor suffix reversed counter header status product
  refine ⟨_,?_,parsedRun.sequence (called.sequence (cleared.sequence emitted))⟩
  have productBound := computed_length_le RationalArithmetic.Product.completeProduct
    RationalArithmetic.Product.productFunction (Complexity.polynomial 3000000 3)
    RationalArithmetic.Product.product_computes (factor++item)
  change product.length ≤ _ at productBound
  simp only [List.length_append,Complexity.polynomial] at productBound
  have linear : factor.length+item.length+1 ≤ (factor.length+item.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (factor.length+item.length)
    have mul := Nat.mul_le_mul_left (factor.length+item.length+1) square
    nlinarith
  omega
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine
abbrev loop : Routine 30 := forEach 3 body
theorem loop_executes (factor : Rat) (row : List Rat) (suffix reversed header status : List Bool)
    (limit : Nat) (bounded : ∀ value∈row,(Encoding.rational.encode value).length≤ limit) :
    ∃ time ≤ row.length*(150000000*((Encoding.rational.encode factor).length+limit+1)^3+2)+1,
      Executes loop
        (file (Encoding.rational.encode factor) (Encoding.sequence (Encoding.framed Encoding.rational) row++suffix)
          reversed (List.replicate row.length true) [] [] header status []) time
        (file (Encoding.rational.encode factor) suffix
          ((Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))).reverse++reversed)
          [] [] [] header status []) := by
  induction row generalizing reversed with
  | nil =>
    have ran := repeat_empty 3 body (file (Encoding.rational.encode factor) suffix reversed [] [] [] header status []) rfl
    exact ⟨1,by simp,⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | cons value rest ih =>
    let factorCode := Encoding.rational.encode factor
    let valueCode := Encoding.rational.encode value
    let input := Encoding.frame valueCode++(Encoding.sequence (Encoding.framed Encoding.rational) rest++suffix)
    let count := List.replicate rest.length true
    let nextReversed := (Encoding.frame (Encoding.rational.encode (factor*value))).reverse++reversed
    let start := file factorCode input reversed (true::count) [] [] header status []
    have counterUpdate : Function.update start 3 count = file factorCode input reversed count [] [] header status [] := by
      funext r; fin_cases r <;> simp [start,file]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := body_executes factorCode valueCode
      (Encoding.sequence (Encoding.framed Encoding.rational) rest++suffix) reversed count header status
    have exactProduct : RationalArithmetic.Product.productFunction (factorCode++valueCode) =
        Encoding.rational.encode (factor*value) := RationalArithmetic.Product.productFunction_rationals factor value
    rw [exactProduct] at bodyStore
    have firstRun := repeat_iteration 3 body start true count rfl bodyTime finishBody
      (by rw [counterUpdate]; exact bodyRun) bodyHalt
    change Machine.run (step loop.program) (bodyTime+2) ⟨0,start⟩ = some ⟨0,finishBody.store⟩ at firstRun
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih nextReversed
      (by intro x member; exact bounded x (List.mem_cons_of_mem value member))
    have currentBound := bounded value (List.mem_cons_self)
    change bodyTime ≤ 150000000*((Encoding.rational.encode factor).length+(Encoding.rational.encode value).length+1)^3 at bodyBound
    have power := Nat.pow_le_pow_left
      (show (Encoding.rational.encode factor).length+(Encoding.rational.encode value).length+1 ≤
        (Encoding.rational.encode factor).length+limit+1 by omega) 3
    refine ⟨bodyTime+2+tailTime,?_,⟨finishTail,?_,tailHalt,?_⟩⟩
    · simp only [List.length_cons]
      nlinarith
    · have combined := Machine.run_add (step loop.program) (bodyTime+2) tailTime ⟨0,start⟩
      rw [firstRun,Option.bind_some,bodyStore] at combined
      rw [tailRun] at combined
      simpa only [start,input,count,factorCode,valueCode,Encoding.sequence,Encoding.framed,
        List.length_cons,List.replicate_succ,List.append_assoc] using combined
    · rw [tailStore]
      simp only [List.map_cons,Encoding.sequence,Encoding.framed,List.reverse_append,List.append_assoc]
      rfl
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine EncodingPrograms
def headerRoles : FullListWorkspace 15 := ⟨![1,28,4,6,3,5,14,15,7,16,17,8,9,10,11,12,13],by decide⟩
abbrev readHeader : Routine 30 := listHeaderRoutine 15 headerRoles
theorem fields_count_le (row : List Rat) : row.length ≤
    (Encoding.sequence (Encoding.framed Encoding.rational) row).length := by
  induction row with
  | nil => rfl
  | cons value rest ih =>
    simp only [Encoding.sequence,List.length_append,List.length_cons,Encoding.framed_length]
    omega
theorem header_parsed (row : List Rat) (suffix : List Bool) :
    Encoding.unframe (Encoding.rationalRow.encode row++suffix) =
      some (row.length.bits,Encoding.sequence (Encoding.framed Encoding.rational) row++suffix) := by
  change Encoding.unframe ((Encoding.frame row.length.bits++Encoding.sequence (Encoding.framed Encoding.rational) row)++suffix)=_
  rw [List.append_assoc,Encoding.unframe_frame]
theorem header_count (row : List Rat) (suffix : List Bool) :
    listCount (Encoding.rationalRow.encode row++suffix)=row.length := by
  simp only [listCount,unframePayload,unframeSuffix,header_parsed,Option.map_some,Option.getD_some]
  rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right]
  have bound := fields_count_le row
  simp only [List.length_append]
  omega
theorem header_accepted (row : List Rat) (suffix : List Bool) :
    listHeaderAccepted (Encoding.rationalRow.encode row++suffix)=true := by
  simp only [listHeaderAccepted,header_parsed,unframePayload,header_count,
    Option.isSome_some,Option.map_some,Option.getD_some]
  simp [Encoding.natural]
theorem readHeader_executes (factor : List Bool) (row : List Rat) (suffix : List Bool) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode row++suffix).length+1)^3,
      Executes readHeader (file factor (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []) time
        (file factor (Encoding.sequence (Encoding.framed Encoding.rational) row++suffix) []
          (List.replicate row.length true) [] [] (Encoding.natural.encode row.length) [true] []) := by
  let store := file factor (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []
  have empty (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) : store (headerRoles i)=[] := by
    fin_cases i <;> simp_all [store,file,headerRoles]
  obtain ⟨time,bounded,ran⟩ := listHeader_executes 15 headerRoles store empty
  have result : listHeaderStore 15 headerRoles store =
      file factor (Encoding.sequence (Encoding.framed Encoding.rational) row++suffix) []
        (List.replicate row.length true) [] [] (Encoding.natural.encode row.length) [true] [] := by
    funext r; fin_cases r <;> simp [listHeaderStore,store,headerRoles,file,header_count,header_accepted,
      unframeSuffix,unframePayload,header_parsed,Encoding.natural]
  rw [result] at ran
  exact ⟨time,bounded,ran⟩
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine
abbrev finish : Routine 30 := sequence (ofProgram (ListPrograms.reverseProgram 30 2 5))
  (sequence (move 29 6 5 7) (sequence (move 29 5 2 7) (clear 28)))
abbrev scaleRoutine : Routine 30 := sequence readHeader (sequence loop finish)
theorem finish_executes (factor suffix coefficients header : List Bool) :
    Executes finish (file factor suffix coefficients.reverse [] [] [] header [true] [])
      (8*coefficients.length+12*header.length+14)
      (file factor suffix (header++coefficients) [] [] [] [] [] []) := by
  have reversed := reverse_executes 30 2 5 (by decide)
    (file factor suffix coefficients.reverse [] [] [] header [true] [])
  have reversedStore : Function.update (Function.update (file factor suffix coefficients.reverse [] [] [] header [true] []) 2 [])
      5 (coefficients.reverse.reverse++[]) = file factor suffix [] [] [] coefficients header [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (2*coefficients.reverse.length+1)
    (Function.update (Function.update (file factor suffix coefficients.reverse [] [] [] header [true] []) 2 [])
      5 (coefficients.reverse.reverse++[])) at reversed
  rw [List.length_reverse,reversedStore] at reversed
  have prepended := move_executes 29 6 5 7 (by decide) (by decide) (by decide)
    (file factor suffix [] [] [] coefficients header [true] []) rfl
  have prependedStore : Function.update (Function.update (file factor suffix [] [] [] coefficients header [true] []) 5
      (header++coefficients)) 6 [] = file factor suffix [] [] [] (header++coefficients) [] [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*header.length+4)
    (Function.update (Function.update (file factor suffix [] [] [] coefficients header [true] []) 5
      (header++coefficients)) 6 []) at prepended
  rw [prependedStore] at prepended
  have moved := move_executes 29 5 2 7 (by decide) (by decide) (by decide)
    (file factor suffix [] [] [] (header++coefficients) [] [true] []) rfl
  have movedStore : Function.update (Function.update (file factor suffix [] [] [] (header++coefficients) [] [true] []) 2
      ((header++coefficients)++[])) 5 [] = file factor suffix (header++coefficients) [] [] [] [] [true] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*(header++coefficients).length+4)
    (Function.update (Function.update (file factor suffix [] [] [] (header++coefficients) [] [true] []) 2
      ((header++coefficients)++[])) 5 []) at moved
  rw [movedStore] at moved
  have cleared := clear_executes (registers := 30) 28 (file factor suffix (header++coefficients) [] [] [] [] [true] [])
  have clearedStore : Function.update (file factor suffix (header++coefficients) [] [] [] [] [true] []) 28 [] =
      file factor suffix (header++coefficients) [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes (clear 28) _ 2 (Function.update (file factor suffix (header++coefficients) [] [] [] [] [true] []) 28 []) at cleared
  rw [clearedStore] at cleared
  convert reversed.sequence (prepended.sequence (moved.sequence cleared)) using 1
  simp only [List.length_append]
  omega
theorem scale_executes (factor : Rat) (row : List Rat) (suffix : List Bool)
    (limit : Nat) (bounded : ∀ value∈row,(Encoding.rational.encode value).length≤ limit) :
    ∃ time ≤ 1800*((Encoding.rationalRow.encode row++suffix).length+1)^3+
      row.length*(150000000*((Encoding.rational.encode factor).length+limit+1)^3+2)+
      8*(Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))).length+
      12*(Encoding.natural.encode row.length).length+17,
      Executes scaleRoutine (file (Encoding.rational.encode factor) (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []) time
        (file (Encoding.rational.encode factor) suffix (Encoding.rationalRow.encode (row.map (factor*·))) [] [] [] [] [] []) := by
  obtain ⟨headerTime,headerBound,headerRun⟩ := readHeader_executes (Encoding.rational.encode factor) row suffix
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes factor row suffix [] (Encoding.natural.encode row.length) [true] limit bounded
  simp only [List.append_nil] at loopRun
  have finalRun := finish_executes (Encoding.rational.encode factor) suffix
    (Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))) (Encoding.natural.encode row.length)
  have result : Encoding.natural.encode row.length++Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·)) =
      Encoding.rationalRow.encode (row.map (factor*·)) := by
    simp only [Encoding.rationalRow,Encoding.list,List.length_map]
  rw [result] at finalRun
  exact ⟨_,by omega,headerRun.sequence (loopRun.sequence finalRun)⟩
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine
theorem product_length_le (factor value : Rat) :
    (Encoding.rational.encode (factor*value)).length ≤
      (Encoding.rational.encode factor).length+(Encoding.rational.encode value).length+
      3000000*((Encoding.rational.encode factor).length+(Encoding.rational.encode value).length+1)^3 := by
  have bounded := computed_length_le RationalArithmetic.Product.completeProduct
    RationalArithmetic.Product.productFunction (Complexity.polynomial 3000000 3)
    RationalArithmetic.Product.product_computes ((Encoding.product Encoding.rational Encoding.rational).encode (factor,value))
  rw [RationalArithmetic.Product.productFunction_rationals] at bounded
  simpa only [Complexity.polynomial,Encoding.product,List.length_append] using bounded
theorem scaled_fields_length_le (factor : Rat) (row : List Rat) (limit : Nat)
    (bounded : ∀ value∈row,(Encoding.rational.encode value).length≤ limit) :
    (Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))).length ≤
      row.length*(2*((Encoding.rational.encode factor).length+limit+
        3000000*((Encoding.rational.encode factor).length+limit+1)^3)+1) := by
  induction row with
  | nil => simp [Encoding.sequence]
  | cons value rest ih =>
    have tail := ih (by intro x member; exact bounded x (List.mem_cons_of_mem value member))
    have current := product_length_le factor value
    have size := bounded value (List.mem_cons_self)
    have power := Nat.pow_le_pow_left (show (Encoding.rational.encode factor).length+(Encoding.rational.encode value).length+1 ≤
      (Encoding.rational.encode factor).length+limit+1 by omega) 3
    simp only [List.map_cons,Encoding.sequence,List.length_append,Encoding.framed_length,List.length_cons]
    nlinarith
theorem member_field_length_le (row : List Rat) (value : Rat) (member : value∈row) :
    (Encoding.rational.encode value).length ≤ (Encoding.sequence (Encoding.framed Encoding.rational) row).length := by
  induction row with
  | nil => simp at member
  | cons head rest ih =>
    simp only [List.mem_cons] at member
    simp only [Encoding.sequence,List.length_append,Encoding.framed_length]
    rcases member with rfl | member
    · omega
    · have tail := ih member
      omega
theorem member_row_length_le (row : List Rat) (value : Rat) (member : value∈row) :
    (Encoding.rational.encode value).length ≤ (Encoding.rationalRow.encode row).length := by
  have bounded := member_field_length_le row value member
  change _ ≤ (Encoding.natural.encode row.length++Encoding.sequence (Encoding.framed Encoding.rational) row).length
  rw [List.length_append]
  omega
theorem scale_executes_polynomial (factor : Rat) (row : List Rat) (suffix : List Bool) :
    ∃ time ≤ 300000000*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode row).length+suffix.length+1)^4,
      Executes scaleRoutine (file (Encoding.rational.encode factor) (Encoding.rationalRow.encode row++suffix) [] [] [] [] [] [] []) time
        (file (Encoding.rational.encode factor) suffix (Encoding.rationalRow.encode (row.map (factor*·))) [] [] [] [] [] []) := by
  let scalar := (Encoding.rational.encode factor).length
  let rowSize := (Encoding.rationalRow.encode row).length
  let total := scalar+rowSize+suffix.length
  obtain ⟨time,bounded,ran⟩ := scale_executes factor row suffix rowSize (member_row_length_le row)
  refine ⟨time,?_,ran⟩
  have outputs := scaled_fields_length_le factor row rowSize (member_row_length_le row)
  have count := fields_count_le row
  have rowEq : rowSize = (Encoding.natural.encode row.length).length+
      (Encoding.sequence (Encoding.framed Encoding.rational) row).length := List.length_append
  have countBound : row.length ≤ total+1 := by omega
  have headerBound : (Encoding.natural.encode row.length).length ≤ total := by omega
  have cube := Nat.pow_le_pow_left (show scalar+rowSize+1 ≤ total+1 by omega) 3
  have inputCube := Nat.pow_le_pow_left (show (Encoding.rationalRow.encode row++suffix).length+1 ≤ total+1 by
    simp only [List.length_append]; change rowSize+suffix.length+1 ≤ _; omega) 3
  have loopBound := Nat.mul_le_mul countBound
    (show 150000000*(scalar+rowSize+1)^3+2 ≤ 150000000*(total+1)^3+2 by omega)
  have outputBound := Nat.mul_le_mul countBound
    (show 2*(scalar+rowSize+3000000*(scalar+rowSize+1)^3)+1 ≤ 2*(total+3000000*(total+1)^3)+1 by omega)
  change (Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))).length ≤
    row.length*(2*(scalar+rowSize+3000000*(scalar+rowSize+1)^3)+1) at outputs
  have positive := Nat.one_le_pow' 3 total
  have linear : total+1 ≤ (total+1)^3 := by
    have square := Nat.one_le_pow' 2 total
    have product := Nat.mul_le_mul_left (total+1) square
    nlinarith
  change time ≤ 300000000*(total+1)^4
  change time ≤ 1800*((Encoding.rationalRow.encode row++suffix).length+1)^3+
    row.length*(150000000*(scalar+rowSize+1)^3+2)+
    8*(Encoding.sequence (Encoding.framed Encoding.rational) (row.map (factor*·))).length+
    12*(Encoding.natural.encode row.length).length+17 at bounded
  rw [show (total+1)^4 = (total+1)^3*(total+1) by ring]
  nlinarith
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowScale
open Routine EncodingPrograms
abbrev prepareInput : Routine 30 := sequence (move 29 0 1 7) (ofProgram (unframeProgram 29 1 0 7))
abbrev complete : Routine 30 := sequence prepareInput (sequence scaleRoutine (move 29 2 1 7))
def inputCodec : Encoding.Codec (Rat×List Rat) := Encoding.product (Encoding.framed Encoding.rational) Encoding.rationalRow
theorem prepareInput_executes (factor : Rat) (row : List Rat) :
    Executes prepareInput (file (inputCodec.encode (factor,row)) [] [] [] [] [] [] [] [])
      (6*(inputCodec.encode (factor,row)).length+5*(Encoding.rational.encode factor).length+7)
      (file (Encoding.rational.encode factor) (Encoding.rationalRow.encode row) [] [] [] [] [] [] []) := by
  let input := inputCodec.encode (factor,row)
  let scalar := Encoding.rational.encode factor
  let rowCode := Encoding.rationalRow.encode row
  have moved := move_executes 29 0 1 7 (by decide) (by decide) (by decide) (file input [] [] [] [] [] [] [] []) rfl
  have movedStore : Function.update (Function.update (file input [] [] [] [] [] [] [] []) 1 (input++[])) 0 [] =
      file [] input [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*input.length+4)
    (Function.update (Function.update (file input [] [] [] [] [] [] [] []) 1 (input++[])) 0 []) at moved
  rw [movedStore] at moved
  let base := file [] input [] [] [] [] [] [] []
  have start : unframeConfig 29 1 0 7 0 base (Encoding.frame scalar++rowCode) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 29 1 0 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 32 => _) = base
    funext r; fin_cases r <;> simp [base,input,scalar,rowCode,inputCodec,Encoding.product,Encoding.framed,file]
  have ran := unframe_frames 29 1 0 7 (by decide) (by decide) (by decide) base scalar rowCode []
  rw [start] at ran
  have parsedRun : Executes (ofProgram (unframeProgram 29 1 0 7)) base (5*scalar.length+2)
      (file scalar rowCode [] [] [] [] [] [] []) := by
    refine ⟨unframeConfig 29 1 0 7 7 base rowCode (scalar++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
    change (fun r : Fin 32 => _) = _
    funext r; fin_cases r <;> simp [unframeConfig,base,file]
  convert moved.sequence parsedRun using 1
  change 6*input.length+5*scalar.length+7 = 6*input.length+4+1+(5*scalar.length+2)
  omega
theorem complete_halts (factor : Rat) (row : List Rat) :
    ∃ steps output,
      steps ≤ 3000000000*((inputCodec.encode (factor,row)).length+1)^4 ∧
      HaltsAt complete.program (inputCodec.encode (factor,row)) steps output ∧
      output.store 1 = Encoding.rationalRow.encode (row.map (factor*·)) := by
  let input := inputCodec.encode (factor,row)
  let factorCode := Encoding.rational.encode factor
  let rowCode := Encoding.rationalRow.encode row
  let resultCode := Encoding.rationalRow.encode (row.map (factor*·))
  have prepared := prepareInput_executes factor row
  obtain ⟨scaleTime,scaleBound,scaled⟩ := scale_executes_polynomial factor row []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at scaled scaleBound
  have moved := move_executes 29 2 1 7 (by decide) (by decide) (by decide)
    (file factorCode [] resultCode [] [] [] [] [] []) rfl
  have movedStore : Function.update (Function.update (file factorCode [] resultCode [] [] [] [] [] []) 1 (resultCode++[])) 2 [] =
      file factorCode resultCode [] [] [] [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*resultCode.length+4)
    (Function.update (Function.update (file factorCode [] resultCode [] [] [] [] [] []) 1 (resultCode++[])) 2 []) at moved
  rw [movedStore] at moved
  obtain ⟨middle,middleRun,_,middleStore⟩ := prepared.sequence scaled
  have startMiddle : initial (sequence prepareInput scaleRoutine).program input = ⟨0,file input [] [] [] [] [] [] [] []⟩ := by
    apply congrArg (Config.mk _)
    funext r; fin_cases r <;> simp [file]
  have dataBound := run_dataLength (initial (sequence prepareInput scaleRoutine).program input) middle
    (6*input.length+5*factorCode.length+7+1+scaleTime) (by rw [startMiddle]; exact middleRun)
  rw [initial_dataLength] at dataBound
  have outputBound : resultCode.length ≤ middle.dataLength := by
    have entry := Finset.single_le_sum (f := fun register => (middle.store register).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (2 : Register (sequence prepareInput scaleRoutine).program))
    have outputEntry : middle.store 2 = resultCode := by
      rw [middleStore]
      simp [file,resultCode]
    rw [← outputEntry]
    exact entry
  obtain ⟨last,ran,halted,stored⟩ := prepared.sequence (scaled.sequence moved)
  refine ⟨6*input.length+5*factorCode.length+7+1+(scaleTime+1+(6*resultCode.length+4)),last,?_,⟨?_,halted⟩,?_⟩
  · have inputLength : input.length = 2*factorCode.length+1+rowCode.length := by
      change (Encoding.frame factorCode++rowCode).length = _
      rw [List.length_append,Encoding.frame_length]
    have factorBound : factorCode.length ≤ input.length := by omega
    have power := Nat.pow_le_pow_left (show factorCode.length+rowCode.length+1 ≤ input.length+1 by omega) 4
    change scaleTime ≤ 300000000*(factorCode.length+rowCode.length+1)^4 at scaleBound
    have linear : input.length+1 ≤ (input.length+1)^4 := by
      have cube := Nat.one_le_pow' 3 input.length
      have product := Nat.mul_le_mul_left (input.length+1) cube
      nlinarith
    change _ ≤ 3000000000*(input.length+1)^4
    omega
  · have start : initial complete.program input = ⟨0,file input [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.RowScale
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
open StackMachine.RowScale
def rowScaleProgram : Program := StackMachine.Compiler.compile complete.program
theorem rowScale_clean (factor : Rat) (row : List Rat) :
    ∃ time output,
      time ≤ (20*(3000000000+30+5)^2)*((inputCodec.encode (factor,row)).length+1)^8 ∧
      HaltsAt rowScaleProgram (inputCodec.encode (factor,row)) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rationalRow.encode (row.map (factor*·))).map bitSymbol) := by
  obtain ⟨steps,last,bounded,halted,stored⟩ := complete_halts factor row
  obtain ⟨time,output,timeBound,executed,tape⟩ := StackMachine.Compiler.compile_halts halted
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · let size := (inputCodec.encode (factor,row)).length
    change 20*(size+30+steps+4)^2 ≤ (20*(3000000000+30+5)^2)*(size+1)^8
    have linear : size+1 ≤ (size+1)^4 := by
      have cube := Nat.one_le_pow' 3 size
      have product := Nat.mul_le_mul_left (size+1) cube
      nlinarith
    have positive := Nat.one_le_pow' 4 size
    have base : size+30+steps+4 ≤ (3000000000+30+5)*(size+1)^4 := by
      change steps ≤ 3000000000*(size+1)^4 at bounded
      omega
    calc
      _ ≤ 20*((3000000000+30+5)*(size+1)^4)^2 :=
        Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
      _ = _ := by ring
  · rw [stored] at tape
    exact tape
end Counting.Machine
end
section
namespace Counting.StackMachine.GaussianRhs
open Routine EncodingPrograms FieldAccess
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def file (source output row value index flag counter header temporary : List Bool) : Fin 13 → List Bool :=
  ![source,output,row,value,index,flag,[],[],[],[],counter,header,temporary]
def state (source output : List Bool) (column : Nat) (counter header : List Bool) : Fin 13 → List Bool :=
  file source output [] [] (List.replicate (column+1) true) [] counter header []
def readerRoles : Fin 8 ↪ Fin 13 := ⟨![2,4,3,5,6,7,8,9],by decide⟩
abbrev readRow : Routine 11 := ofProgram (unframeProgram 10 0 2 6)
abbrev readValue : Routine 11 := preservingRead 5 readerRoles
abbrev discard : Routine 11 := sequence (clear 2) (clear 5)
abbrev emitValue : Routine 11 := sequence (frameRoutine 10 3 12 6)
  (ofProgram (ListPrograms.reverseProgram 11 12 1))
abbrev body : Routine 11 := sequence readRow (sequence readValue (sequence discard emitValue))
theorem readRow_executes (row : List Rat) (suffix output : List Bool) (column : Nat) (counter header : List Bool) :
    Executes readRow
      (state (Encoding.frame (Encoding.rationalRow.encode row)++suffix) output column counter header)
      (5*(Encoding.rationalRow.encode row).length+2)
      (file suffix output (Encoding.rationalRow.encode row) [] (List.replicate (column+1) true) [] counter header []) := by
  have ran := unframe_canonical_executes 10 (0 : Fin 13) 2 6 (by decide) (by decide) (by decide)
    (state (Encoding.frame (Encoding.rationalRow.encode row)++suffix) output column counter header)
    (Encoding.rationalRow.encode row) suffix rfl rfl
  convert ran using 1
  · rfl
  · funext r;fin_cases r <;> simp [state,file]
theorem readValue_executes (row : List Rat) (value : Rat) (column : Nat) (selected : row[column]?=some value)
    (suffix output counter header : List Bool) :
    ∃ time ≤ 10*(Encoding.rationalRow.encode row).length+8*(column+1)+14,
      Executes readValue
        (file suffix output (Encoding.rationalRow.encode row) [] (List.replicate (column+1) true) [] counter header []) time
        (file suffix output (Encoding.rationalRow.encode row) (Encoding.rational.encode value)
          (List.replicate (column+1) true) [true] counter header []) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rational 5 readerRoles
    (file suffix output (Encoding.rationalRow.encode row) [] (List.replicate (column+1) true) [] counter header [])
    row column rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r;fin_cases r <;> simp [file,readerRoles,selected]
theorem discard_executes (source output row value index counter header : List Bool) :
    Executes discard (file source output row value index [true] counter header []) (row.length+4)
      (file source output [] value index [] counter header []) := by
  have a := clear_executes (2 : Fin 13) (file source output row value index [true] counter header [])
  have middle : Function.update (file source output row value index [true] counter header []) 2 []=
      file source output [] value index [true] counter header [] := by
    funext r;fin_cases r <;> simp [file]
  rw [middle] at a
  have b := clear_executes (5 : Fin 13) (file source output [] value index [true] counter header [])
  have final : Function.update (file source output [] value index [true] counter header []) 5 []=
      file source output [] value index [] counter header [] := by
    funext r;fin_cases r <;> simp [file]
  rw [final] at b
  exact a.sequence b
theorem emitValue_executes (source output value index counter header : List Bool) :
    Executes emitValue (file source output [] value index [] counter header [])
      (9*value.length+8)
      (file source ((Encoding.frame value).reverse++output) [] [] index [] counter header []) := by
  have a := frame_executes_updates 10 (3 : Fin 13) 12 6 (by decide) (by decide) (by decide)
    (file source output [] value index [] counter header []) rfl
  have middle : Function.update (Function.update (file source output [] value index [] counter header []) 3 [])
      12 (Encoding.frame value++[]) = file source output [] [] index [] counter header (Encoding.frame value) := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*value.length+4)
    (Function.update (Function.update (file source output [] value index [] counter header []) 3 [])
      12 (Encoding.frame value++[])) at a
  rw [middle] at a
  have b := reverse_executes 11 (12 : Fin 13) 1 (by decide)
    (file source output [] [] index [] counter header (Encoding.frame value))
  have final : Function.update (Function.update (file source output [] [] index [] counter header (Encoding.frame value)) 12 [])
      1 ((Encoding.frame value).reverse++output)=file source ((Encoding.frame value).reverse++output) [] [] index [] counter header [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (2*(Encoding.frame value).length+1)
    (Function.update (Function.update (file source output [] [] index [] counter header (Encoding.frame value)) 12 [])
      1 ((Encoding.frame value).reverse++output)) at b
  rw [final,Encoding.frame_length] at b
  convert a.sequence b using 1
  omega
theorem body_executes (row : List Rat) (value : Rat) (column : Nat) (selected : row[column]?=some value)
    (suffix output counter header : List Bool) :
    ∃ time ≤ 100*((Encoding.rationalRow.encode row).length+column+2),
      Executes body (state (Encoding.frame (Encoding.rationalRow.encode row)++suffix) output column counter header) time
        (state suffix ((Encoding.frame (Encoding.rational.encode value)).reverse++output) column counter header) := by
  have a := readRow_executes row suffix output column counter header
  obtain ⟨readTime,readBound,b⟩ := readValue_executes row value column selected suffix output counter header
  have c := discard_executes suffix output (Encoding.rationalRow.encode row) (Encoding.rational.encode value)
    (List.replicate (column+1) true) counter header
  have d := emitValue_executes suffix output (Encoding.rational.encode value) (List.replicate (column+1) true) counter header
  have member := List.mem_of_getElem? selected
  have valueBound := RowScale.member_row_length_le row value member
  exact ⟨_,by omega,a.sequence (b.sequence (c.sequence d))⟩
end Counting.StackMachine.GaussianRhs
end


