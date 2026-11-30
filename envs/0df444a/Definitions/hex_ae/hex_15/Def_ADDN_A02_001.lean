-- Prove2me | Definitions.hex_ae.hex_15.Def_ADDN_A02_001
-- name    : ADDN_A02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:05:47.434355+00:00
-- url     : https://prove2.me/theorems/ae1525d9-35ad-5129-bf77-2914da9a550e
-- title:
--   ADDN library part A02_001
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditPrefixRounds`, `Counting.StackAuditPrefixWidth`, `Counting.StackAuditPrefixSetup`, `Counting.StackAuditPrefixChildItem`, `Counting.AuditPrefixChildRange`, `Counting.StackRationalProduct` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_000`, `Definitions.Def_ADDN_A01_002`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_56.hex_e6.Def_ADDN_A01_000
import Definitions.hex_2a.hex_d0.Def_ADDN_A01_002

section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def prefixRoundRoles : Fin 44 ↪ Fin 52 :=
  ⟨fun r=>if r=20 then 40 else if r=39 then 42 else if r=40 then 20
    else if r=41 then 45 else if r=42 then 39 else if r=43 then 51
    else ⟨r.val,by omega⟩,by decide⟩
abbrev prepareRounds : Routine 50 := relocate AuditPropagation.preparePropagationRounds prefixRoundRoles
theorem prepareRounds_executes (store : Store 50) (last n : Nat)
    (lastAt : store 39=last.bits) (countAt : store 20=List.replicate n true)
    (empty : ∀ i : Fin 52,i∈({0,2,3,4,5,6,7,8,9,10,13,45,51}:Finset (Fin 52)) → store i=[]) :
    ∃ time ≤ 1000*(n+last.size+1)^3,Executes prepareRounds store time
      (Function.update store 45 (List.replicate (min last n) true)) := by
  let localStore:Store 42:=store ∘ prefixRoundRoles
  obtain ⟨time,bound,run⟩:=AuditPropagation.preparePropagationRounds_executes localStore last n
    (by simpa [localStore,prefixRoundRoles] using lastAt)
    (by simpa [localStore,prefixRoundRoles] using countAt) (by
      intro i member;simp only [Finset.mem_insert,Finset.mem_singleton] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        exact empty _ (by decide +kernel))
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame AuditPropagation.preparePropagationRounds prefixRoundRoles store
    (Function.update store 45 (List.replicate (min last n) true)) localStore _ time rfl _ _ run
  · intro i
    by_cases h : i=41
    · subst h;show Function.update store 45 _ 45=_;simp
    · have h' : prefixRoundRoles i≠45:=fun e=>h (prefixRoundRoles.injective (e.trans (by decide +kernel)))
      rw [Function.update_of_ne h,Function.update_of_ne h'];rfl
  · intro r outside
    have different:r≠45 := by intro same;subst r;exact outside 41 rfl
    simp [different]
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
abbrev widthGuard : Routine 50 := sequence (relocate (countCompare .level) childClassifyRoles)
  (mergeFlag 35 1)
theorem widthGuard_executes (store : Store 50) (vista : Executable.Vista)
    (level candidate : Nat) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e24 : store 24=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e32 : store 32=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (levelAt : store 30=level.bits) (candidateAt : store 21=candidate.bits) :
    ∃ time ≤ 31000*((store 17).length+level.size+candidate.size+1)^5,
      Executes widthGuard store time (Function.update store 1
        ((accepted && decide ((Executable.levelNodes vista level).length≤ candidate))::tail)) := by
  let localStore:Store 34:=store ∘ childClassifyRoles
  have localWork (r:Fin 36) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    apply work (childClassifyRoles r) small
    intro same;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) same)
  obtain ⟨time,bound,run⟩:=countCompare_executes .level vista localStore accepted tail status localWork
    e18 e19 e24 e28 e29 e31 e33 e34 e35 suffix source nodeCount level 0 candidate levelAt
    (by simpa [localStore,childClassifyRoles] using e32) candidateAt
  rw [countRange_full_level] at run
  let passed:=decide ((Executable.levelNodes vista level).length≤ candidate)
  let checked:=Function.update store 35 [passed]
  have a:Executes (relocate (countCompare .level) childClassifyRoles) store time checked := by
    apply relocate_executes_frame (countCompare .level) childClassifyRoles store checked localStore _ time rfl _ _ run
    · intro r;fin_cases r <;> simp [checked,localStore,childClassifyRoles,passed]
    · intro r outside
      have n35:r≠35 := by intro same;subst r;exact outside 35 rfl
      simp [checked,n35]
  have b:=mergeFlag_executes 35 1 (by decide) (by decide) (by decide) checked
    (by simp [checked,work]) passed accepted tail (by simp [checked]) (by simp [checked,status])
  have final : Function.update (Function.update checked 35 []) 1 ((accepted && passed)::tail)=
      Function.update store 1 ((accepted && passed)::tail) := by
    simp only [checked,Function.update_idem]
    rw [←e35,Function.update_eq_self]
  rw [final] at b
  change time≤30000*((store 17).length+level.size+Nat.size 0+candidate.size+1)^5 at bound
  simp only [Nat.size_zero,Nat.add_zero] at bound
  have one : 1≤((store 17).length+level.size+candidate.size+1)^5 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence b⟩
abbrev rootLeaderGuard : Routine 50 := sequence (relocate (countPositive .leader) childClassifyRoles)
  (mergeFlag 35 1)
theorem rootLeaderGuard_executes (store : Store 50) (vista : Executable.Vista)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e30 : store 30=[]) (e31 : store 31=[]) (e32 : store 32=[]) (e33 : store 33=[])
    (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true) :
    ∃ time ≤ 21000*((store 17).length+1)^5,
      Executes rootLeaderGuard store time (Function.update store 1
        ((accepted && (Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader))::tail)) := by
  let localStore:Store 34:=store ∘ childClassifyRoles
  have localWork (r:Fin 36) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    apply work (childClassifyRoles r) small
    intro same;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) same)
  obtain ⟨time,bound,run⟩:=countPositive_executes .leader vista localStore accepted tail status localWork
    e18 e19 e28 e29 e31 e33 e34 e35 suffix source nodeCount 0 0
    (by simpa [localStore,childClassifyRoles] using e30)
    (by simpa [localStore,childClassifyRoles] using e32)
  have predicate : decide (0<countRange vista .leader 0 0 0 vista.nodes.size)=
      (Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,countRange_leader_positive]
  rw [predicate] at run
  let passed:=(Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader)
  let checked:=Function.update store 35 [passed]
  have a:Executes (relocate (countPositive .leader) childClassifyRoles) store time checked := by
    apply relocate_executes_frame (countPositive .leader) childClassifyRoles store checked localStore _ time rfl _ _ run
    · intro r;fin_cases r <;> simp [checked,localStore,childClassifyRoles,passed]
    · intro r outside
      have n35:r≠35 := by intro same;subst r;exact outside 35 rfl
      simp [checked,n35]
  have b:=mergeFlag_executes 35 1 (by decide) (by decide) (by decide) checked
    (by simp [checked,work]) passed accepted tail (by simp [checked]) (by simp [checked,status])
  have final : Function.update (Function.update checked 35 []) 1 ((accepted && passed)::tail)=
      Function.update store 1 ((accepted && passed)::tail) := by
    simp only [checked,Function.update_idem]
    rw [←e35,Function.update_eq_self]
  rw [final] at b
  change time≤20010*((store 17).length+Nat.size 0+Nat.size 0+1)^5 at bound
  simp only [Nat.size_zero,Nat.add_zero] at bound
  have one : 1≤((store 17).length+1)^5 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def rootAccepted (vista : Executable.Vista) (candidate : Nat) : Bool :=
  (Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader) &&
    decide ((Executable.levelNodes vista 0).length≤ candidate)
def loopSeed (vista : Executable.Vista) (leaders candidate last : Nat) : Store 50 :=
  Function.update (Function.update (Function.update (Function.update
    (openingFile vista leaders candidate last true) 21 candidate.bits)
      45 (List.replicate last true)) 1 [rootAccepted vista candidate]) 30 [true]
abbrev prepareActive : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 38 21 51))
  (sequence prepareRounds (sequence rootLeaderGuard (sequence widthGuard (pushBit 30 true))))
theorem prepareActive_executes (vista : Executable.Vista) (leaders candidate last : Nat)
    (fits : last≤ vista.nodes.size) :
    ∃ time ≤ 60000*((inputWord vista leaders candidate last).length+1)^5,
      Executes prepareActive (openingFile vista leaders candidate last true) time
        (loopSeed vista leaders candidate last) := by
  let initial:=openingFile vista leaders candidate last true
  have a:=copy_executes 49 (38:Fin 52) 21 51 (by decide) (by decide) (by decide) initial
    (by simp [initial,openingFile,tableFile,inputFile])
  have source : initial 38=candidate.bits := by simp [initial,openingFile,tableFile,inputFile]
  have target : initial 21=[] := by simp [initial,openingFile,tableFile,inputFile]
  rw [source,target,List.append_nil] at a
  let copied:=Function.update initial 21 candidate.bits
  obtain ⟨roundTime,roundBound,b⟩:=prepareRounds_executes copied last vista.nodes.size
    (by simp [copied,initial,openingFile,tableFile,inputFile])
    (by simp [copied,initial,openingFile,tableFile]) (by
      intro i member;fin_cases i <;> simp_all [copied,initial,openingFile,tableFile,inputFile])
  rw [Nat.min_eq_left fits] at b
  let ready:=Function.update copied 45 (List.replicate last true)
  have readyWork (r:Fin 52) (small:r.val<17) (different:r≠1) : ready r=[] := by
    fin_cases r <;> simp_all [ready,copied,initial,openingFile,tableFile,inputFile]
  obtain ⟨leaderTime,leaderBound,c⟩:=rootLeaderGuard_executes ready vista true []
    (by simp [ready,copied,initial,openingFile]) readyWork
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [ready,copied,initial,openingFile,tableFile,inputFile])
    (Encoding.natural.encode vista.bottom) (by simp [ready,copied,initial,openingFile,tableFile])
    (by simp [ready,copied,initial,openingFile,tableFile])
  simp only [Bool.true_and] at c
  let hasLeader:=(Executable.levelNodes vista 0).any (fun i=>(vista.node i).leader)
  let leaderChecked:=Function.update ready 1 [hasLeader]
  have leaderWork (r:Fin 52) (small:r.val<17) (different:r≠1) : leaderChecked r=[] := by
    simp [leaderChecked,different,readyWork r small different]
  obtain ⟨widthTime,widthBound,d⟩:=widthGuard_executes leaderChecked vista 0 candidate hasLeader []
    (by simp [leaderChecked]) leaderWork
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile])
    (Encoding.natural.encode vista.bottom) (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile])
    (by simp [leaderChecked,ready,copied,initial,openingFile,tableFile,inputFile,Nat.bits])
    (by simp [leaderChecked,ready,copied])
  let checked:=Function.update ready 1 [rootAccepted vista candidate]
  have dResult : Function.update leaderChecked 1
      [hasLeader && decide ((Executable.levelNodes vista 0).length≤ candidate)]=checked := by
    simp [leaderChecked,checked,rootAccepted,hasLeader]
  rw [dResult] at d
  have e:=pushBit_executes (30:Fin 52) true checked
  have empty30 : checked 30=[] := by simp [checked,ready,copied,initial,openingFile,tableFile,inputFile]
  rw [empty30] at e
  change Executes _ checked 1 (loopSeed vista leaders candidate last) at e
  let table:=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  have tableReady : ready 17=table := by simp [ready,copied,initial,openingFile,tableFile,table]
  have tableChecked : leaderChecked 17=table := by simp [leaderChecked,tableReady]
  rw [tableReady] at leaderBound
  rw [tableChecked] at widthBound
  simp only [Nat.size_zero,Nat.add_zero] at widthBound
  have tableLength : table.length≤(Encoding.vista.encode vista).length := by
    change table.length≤(Encoding.natural.encode vista.nodes.size++
      Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length
    dsimp only [table]
    simp only [List.length_append];omega
  have nodes:=Encoding.vista_nodes_le_length vista
  have length:=inputWord_length vista leaders candidate last
  let L:=(inputWord vista leaders candidate last).length+1
  have positive:1≤ L := by dsimp only [L];omega
  have linear:L≤ L^5:=Nat.le_self_pow (by decide) _
  have one:1≤ L^5:=Nat.one_le_pow _ _ positive
  have roundLimit:roundTime≤1000*L^5:=roundBound.trans
    (Nat.mul_le_mul_left 1000 ((Nat.pow_le_pow_left (by dsimp only [L];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have leaderLimit:leaderTime≤21000*L^5:=leaderBound.trans
    (Nat.mul_le_mul_left 21000 (Nat.pow_le_pow_left (by dsimp only [L];omega) 5))
  have widthLimit:widthTime≤31000*L^5:=widthBound.trans
    (Nat.mul_le_mul_left 31000 (Nat.pow_le_pow_left (by dsimp only [L];omega) 5))
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  simp only [Encoding.bits_length]
  change 5*candidate.size+2+1+(roundTime+1+(leaderTime+1+(widthTime+1+1)))≤60000*L^5
  have candidateSize:candidate.size≤ L := by dsimp only [L];omega
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev advanceParent : Routine 50 := sequence (DagValidation.incrementRoutine 49 0 32 4) (pushBit 36 true)
theorem advanceParent_executes (store : Store 50) (index : Nat)
    (e0 : store 0=[]) (e4 : store 4=[]) (current : store 32=(index+1).bits) :
    ∃ time ≤ 4*(index+1).size+9,Executes advanceParent store time
      (Function.update (Function.update store 32 (index+1+1).bits) 36 (true::store 36)) := by
  obtain ⟨time,bound,a⟩:=DagValidation.increment_natural 49 (0:Fin 52) 32 4
    (by decide) (by decide) (by decide) store e0 e4 (index+1) current
  have b:=pushBit_executes (36:Fin 52) true (Function.update store 32 (index+1+1).bits)
  have indexAt : Function.update store 32 (index+1+1).bits 36=store 36 := by simp
  rw [indexAt] at b
  exact ⟨_,by omega,a.sequence b⟩
abbrev childItem : Routine 50 := sequence childSelected advanceParent
def childItemResult (store : Store 50) (index : Nat) (present unique : Bool)
    (tailPresent tailUnique : List Bool) (predicates : Bool×Bool) : Store 50 :=
  Function.update (Function.update (childSelectedResult store present unique tailPresent tailUnique predicates)
    32 (index+1+1).bits) 36 (true::store 36)
theorem childItem_executes (store : Store 50) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (level : Nat) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (indexAt : (store 36).length=index.val) (parentAt : store 32=(index.val+1).bits)
    (levelAt : store 41=level.bits) (childAt : store 30=(level+1).bits)
    (present unique : Bool) (tailPresent tailUnique : List Bool)
    (presentAt : store 42=present::tailPresent) (uniqueAt : store 43=unique::tailUnique) :
    ∃ time ≤ 41000*((store 17).length+level.size+(level+1).size+(index.val+1).size+1)^5,
      Executes childItem store time
        (childItemResult store index.val present unique tailPresent tailUnique (childPredicates vista level index.val)) := by
  obtain ⟨selectedTime,selectedBound,a⟩:=childSelected_executes store vista index level accepted tail status work
    e18 e19 e28 e29 e31 e33 e34 e35 suffix source nodeCount indexAt parentAt levelAt childAt
    present unique tailPresent tailUnique presentAt uniqueAt
  let selected:=childSelectedResult store present unique tailPresent tailUnique (childPredicates vista level index.val)
  obtain ⟨advanceTime,advanceBound,b⟩:=advanceParent_executes selected index.val
    (by simp [selected,childSelectedResult,work]) (by simp [selected,childSelectedResult,work])
    (by simp [selected,childSelectedResult,parentAt])
  have indexSame : selected 36=store 36 := by simp [selected,childSelectedResult]
  rw [indexSame] at b
  have one : 1≤((store 17).length+level.size+(level+1).size+(index.val+1).size+1)^5 :=
    Nat.one_le_pow _ _ (by omega)
  have linear : (store 17).length+level.size+(level+1).size+(index.val+1).size+1≤
      ((store 17).length+level.size+(level+1).size+(index.val+1).size+1)^5 := Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
def childRange (vista : Executable.Vista) (level start count : Nat) : Bool×Bool :=
  ((List.range' start count).all (fun i=>(childPredicates vista level i).1),
   (List.range' start count).all (fun i=>(childPredicates vista level i).2))
@[simp] theorem childRange_zero (vista : Executable.Vista) (level start : Nat) :
    childRange vista level start 0=(true,true) := rfl
theorem childRange_succ (vista : Executable.Vista) (level start count : Nat) :
    childRange vista level start (count+1)=
      ((childPredicates vista level start).1 && (childRange vista level (start+1) count).1,
       (childPredicates vista level start).2 && (childRange vista level (start+1) count).2) := by
  simp only [childRange,List.range'_succ,List.all_cons]
theorem childRange_present (vista : Executable.Vista) (level : Nat) :
    (childRange vista level 0 vista.nodes.size).1=childrenPresent vista level := by
  simp only [childRange,←List.range_eq_range',childrenPresent]
  congr 1
  funext i
  simp only [childPredicates]
  split <;> rfl
theorem childRange_flat (vista : Executable.Vista) (valid : vista.valid=true) (level : Nat)
    (within : level≤(vista.node vista.bottom).level) :
    (childRange vista level 0 vista.nodes.size).2=Executable.flat vista (level+1) := by
  have nonempty:=Executable.levelNodes_nonempty_of_le vista valid level within
  have positive : 0<countRange vista .level level 0 0 vista.nodes.size := by
    rw [countRange_full_level]
    exact List.length_pos_iff.mpr nonempty
  rw [←countFlat_eq]
  simp only [countFlat,Nat.add_sub_cancel_right,decide_true,positive]
  simp only [childRange,←List.range_eq_range']
  congr 1
  funext i
  simp only [childPredicates]
  split <;> rfl
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic.Product
open Routine
def file (a b c d sa sc numerator denominator sign common : List Bool) : Fin 20 → List Bool :=
  ![a,b,c,d,sa,sc,numerator,denominator,sign,common,[],[],[],[],[],[],[],[],[],[]]
def numeratorRoles : Fin 13 ↪ Fin 20 := ⟨![0,2,6,10,11,12,13,14,15,16,17,18,19],by decide⟩
def denominatorRoles : Fin 13 ↪ Fin 20 := ⟨![1,3,7,10,11,12,13,14,15,16,17,18,19],by decide⟩
def normalizeRoles : Fin 16 ↪ Fin 20 := ⟨![6,7,9,0,1,8,10,11,12,13,14,15,16,17,18,19],by decide⟩
abbrev numeratorRoutine : Routine 18 := relocate NaturalCall.multiplicationRoutine numeratorRoles
abbrev denominatorRoutine : Routine 18 := relocate NaturalCall.multiplicationRoutine denominatorRoles
abbrev signCase (first : Bool) : Routine 18 := EncodingPrograms.branchRoutine 5
  (pushBit 8 (!first)) (pushBit 8 first)
abbrev signRoutine : Routine 18 := EncodingPrograms.branchRoutine 4 (signCase true) (signCase false)
abbrev prepare : Routine 18 := sequence numeratorRoutine
  (sequence denominatorRoutine (sequence signRoutine (sequence (clear 0) (clear 1))))
abbrev normalized : Routine 18 := relocate normalizationRoutine normalizeRoles
abbrev productRoutine : Routine 18 := sequence prepare normalized
theorem numerator_executes (a b c d sa sc : List Bool) :
    ∃ time ≤ 82000*(a.length+c.length+1)^3,
      Executes numeratorRoutine (file a b c d sa sc [] [] [] []) time
        (file a b c d sa sc (Encoding.value a*Encoding.value c).bits [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.multiplication_executes a c
  have restricted : (file a b c d sa sc [] [] [] []) ∘ numeratorRoles = NaturalCall.file a c [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have called := NaturalCall.callAt_executes NaturalCall.multiplicationRoutine numeratorRoles
    (file a b c d sa sc [] [] [] []) a c _ time restricted ran
  have result : Function.update (file a b c d sa sc [] [] [] []) (numeratorRoles 2)
      (Encoding.value a*Encoding.value c).bits = file a b c d sa sc (Encoding.value a*Encoding.value c).bits [] [] [] := by
    funext r; fin_cases r <;> rfl
  rw [result] at called
  exact ⟨time,bounded,called⟩
theorem denominator_executes (a b c d sa sc numerator : List Bool) :
    ∃ time ≤ 82000*(b.length+d.length+1)^3,
      Executes denominatorRoutine (file a b c d sa sc numerator [] [] []) time
        (file a b c d sa sc numerator (Encoding.value b*Encoding.value d).bits [] []) := by
  obtain ⟨time,bounded,ran⟩ := NaturalCall.multiplication_executes b d
  have restricted : (file a b c d sa sc numerator [] [] []) ∘ denominatorRoles = NaturalCall.file b d [] [] [] [] [] := by
    funext r; fin_cases r <;> rfl
  have called := NaturalCall.callAt_executes NaturalCall.multiplicationRoutine denominatorRoles
    (file a b c d sa sc numerator [] [] []) b d _ time restricted ran
  have result : Function.update (file a b c d sa sc numerator [] [] []) (denominatorRoles 2)
      (Encoding.value b*Encoding.value d).bits = file a b c d sa sc numerator (Encoding.value b*Encoding.value d).bits [] [] := by
    funext r; fin_cases r <;> rfl
  rw [result] at called
  exact ⟨time,bounded,called⟩
theorem sign_executes (a b c d numerator denominator : List Bool) (sa sc : Bool) :
    Executes signRoutine (file a b c d [sa] [sc] numerator denominator [] []) 3
      (file a b c d [] [] numerator denominator [xor sa sc] []) := by
  have emitted (sign : Bool) : Executes (pushBit (registers := 18) 8 sign)
      (file a b c d [] [] numerator denominator [] []) 1
      (file a b c d [] [] numerator denominator [sign] []) := by
    have pushed := pushBit_executes (registers := 18) 8 sign (file a b c d [] [] numerator denominator [] [])
    have result : Function.update (file a b c d [] [] numerator denominator [] []) 8 [sign] =
        file a b c d [] [] numerator denominator [sign] [] := by
      funext r; fin_cases r <;> rfl
    change Executes _ _ 1 (Function.update (file a b c d [] [] numerator denominator [] []) 8 [sign]) at pushed
    rw [result] at pushed
    exact pushed
  have resetSecond : Function.update (file a b c d [] [sc] numerator denominator [] []) 5 [] =
      file a b c d [] [] numerator denominator [] [] := by
    funext r; fin_cases r <;> rfl
  have second := Signed.branch_bit 5 (pushBit 8 (!sa)) (pushBit 8 sa)
    (file a b c d [] [sc] numerator denominator [] []) (file a b c d [] [] numerator denominator [xor sa sc] [])
    sc 1 rfl (by rw [resetSecond]; cases sa <;> cases sc <;> exact emitted _)
  have resetFirst : Function.update (file a b c d [sa] [sc] numerator denominator [] []) 4 [] =
      file a b c d [] [sc] numerator denominator [] [] := by
    funext r; fin_cases r <;> rfl
  exact Signed.branch_bit 4 (signCase true) (signCase false)
    (file a b c d [sa] [sc] numerator denominator [] []) (file a b c d [] [] numerator denominator [xor sa sc] [])
    sa 2 rfl (by rw [resetFirst]; cases sa <;> exact second)
theorem prepare_executes (a b c d : List Bool) (sa sc : Bool) :
    ∃ time ≤ 170000*(a.length+b.length+c.length+d.length+1)^3,
      Executes prepare (file a b c d [sa] [sc] [] [] [] []) time
        (file [] [] c d [] [] (Encoding.value a*Encoding.value c).bits
          (Encoding.value b*Encoding.value d).bits [xor sa sc] []) := by
  let num := (Encoding.value a*Encoding.value c).bits
  let den := (Encoding.value b*Encoding.value d).bits
  obtain ⟨numTime,numBound,numRan⟩ := numerator_executes a b c d [sa] [sc]
  obtain ⟨denTime,denBound,denRan⟩ := denominator_executes a b c d [sa] [sc] num
  have signed := sign_executes a b c d num den sa sc
  have firstCleared := clear_executes (registers := 18) 0 (file a b c d [] [] num den [xor sa sc] [])
  have firstStore : Function.update (file a b c d [] [] num den [xor sa sc] []) 0 [] =
      file [] b c d [] [] num den [xor sa sc] [] := by
    funext r; fin_cases r <;> rfl
  change Executes (clear 0) _ (a.length+1) (Function.update (file a b c d [] [] num den [xor sa sc] []) 0 []) at firstCleared
  rw [firstStore] at firstCleared
  have secondCleared := clear_executes (registers := 18) 1 (file [] b c d [] [] num den [xor sa sc] [])
  have secondStore : Function.update (file [] b c d [] [] num den [xor sa sc] []) 1 [] =
      file [] [] c d [] [] num den [xor sa sc] [] := by
    funext r; fin_cases r <;> rfl
  change Executes (clear 1) _ (b.length+1) (Function.update (file [] b c d [] [] num den [xor sa sc] []) 1 []) at secondCleared
  rw [secondStore] at secondCleared
  refine ⟨_,?_,numRan.sequence (denRan.sequence (signed.sequence (firstCleared.sequence secondCleared)))⟩
  have np := Nat.pow_le_pow_left (show a.length+c.length+1 ≤ a.length+b.length+c.length+d.length+1 by omega) 3
  have dp := Nat.pow_le_pow_left (show b.length+d.length+1 ≤ a.length+b.length+c.length+d.length+1 by omega) 3
  have linear : a.length+b.length+c.length+d.length+1 ≤ (a.length+b.length+c.length+d.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (a.length+b.length+c.length+d.length)
    have product := Nat.mul_le_mul_left (a.length+b.length+c.length+d.length+1) square
    nlinarith
  omega
end Counting.StackMachine.RationalArithmetic.Product
end


