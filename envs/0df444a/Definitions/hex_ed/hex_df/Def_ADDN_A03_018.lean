-- Prove2me | Definitions.hex_ed.hex_df.Def_ADDN_A03_018
-- name    : ADDN_A03_018
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:03:47.069538+00:00
-- url     : https://prove2.me/theorems/eddf2742-4ed9-5d7e-bf2a-9c0745288c6e
-- title:
--   ADDN library part A03_018
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditPropagationAnchorStage`, `Counting.StackAuditPropagationLevelLoop`, `Counting.StackAuditPropagationDownItem`, `Counting.StackAuditPropagationDownLoop`, `Counting.AuditPropagationLevelSize`, `Counting.StackAuditPropagationLevelBounds`, `Counting.StackAuditPropagationDownBounds`, `Counting.StackAuditPropagationDownStage`, `Counting.AuditPropagationAssignedSize`, `Counting.StackAuditPropagationPrepared`, `Counting.StackAuditPropagationFinish`, `Counting.StackRealizabilityBitLookup` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_004`, `Definitions.Def_ADDN_A02_019`, `Definitions.Def_ADDN_A02_021`, `Definitions.Def_ADDN_A01_042`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_5c.hex_a8.Def_ADDN_A02_004
import Definitions.hex_1e.hex_80.Def_ADDN_A02_019
import Definitions.hex_20.hex_40.Def_ADDN_A02_021
import Definitions.hex_a6.hex_c6.Def_ADDN_A01_042
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def anchorStageRoles : Fin 37 ↪ Fin 44 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 44=>r.val) equal)⟩
abbrev anchorStage : Routine 42 := relocate anchorLoop anchorStageRoles
def assigned (vista : Executable.Vista) (anchor : Nat) (values : Array Nat) : Array Nat :=
  Executable.assignEntries ((Executable.levelNodes vista anchor).zip values.toList) (Array.replicate vista.nodes.size 0)
def anchorStageStore (store : Store 42) (vista : Executable.Vista) (anchor : Nat) (values : Array Nat) : Store 42 :=
  Function.update (Function.update (Function.update (Function.update store 32 []) 18
    (List.replicate vista.nodes.size true)) 36
      (Encoding.sequence Encoding.natural (remainingValues anchor vista.nodes.toList values.toList))) 35
        ((Encoding.array Encoding.natural).encode (assigned vista anchor values))
theorem anchorStage_executes (store : Store 42) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 44,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e21 : store 21=[]) (e31 : store 31=[])
    (vista : Executable.Vista) (anchor : Nat) (values : Array Nat)
    (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (query : store 30=anchor.bits)
    (array : store 35=(Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0))
    (source : store 36=Encoding.sequence Encoding.natural values.toList)
    (counter : store 32=List.replicate vista.nodes.size true) :
    ∃ time ≤ vista.nodes.size*(9000*((store 17).length+(store 35).length+(store 36).length+
        anchor.size+vista.nodes.size+1)^4+2)+1,
      Executes anchorStage store time (anchorStageStore store vista anchor values) := by
  let localStore : Store 35 := store ∘ anchorStageRoles
  have localWork (r : Fin 37) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    apply work (anchorStageRoles r) small
    intro equal;apply different
    exact Fin.ext (congrArg (fun i:Fin 44=>i.val) equal)
  obtain ⟨time,bounded,body⟩ := anchorLoop_executes localStore accepted tail status localWork e19 e21 e31
    vista.nodes.toList vista.nodes.toList 0 (by omega) (by intro i hi;simp only [Nat.zero_add])
    (Encoding.natural.encode vista.bottom) input e18 anchor query (Array.replicate vista.nodes.size 0)
    (by simp) array values.toList source (List.replicate vista.nodes.size true) counter (by simp)
  refine ⟨time,?_,?_⟩
  · simpa [localStore,anchorStageRoles] using bounded
  · apply relocate_executes_frame anchorLoop anchorStageRoles _ _ _ _ time rfl _ _ body
    · intro r;fin_cases r <;>
        simp [anchorStageStore,anchorLoopStore,localStore,anchorStageRoles,assigned,assignScan_vista]
    · intro r outside
      have n18 : r≠18 := by intro same;subst r;exact outside 18 rfl
      have n32 : r≠32 := by intro same;subst r;exact outside 32 rfl
      have n35 : r≠35 := by intro same;subst r;exact outside 35 rfl
      have n36 : r≠36 := by intro same;subst r;exact outside 36 rfl
      simp [anchorStageStore,n18,n32,n35,n36]
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev levelLoop : Routine 38 := forEach 32 levelItem
def levelLoopBudget (vista : Executable.Vista) (r tableLength start : Nat) : Nat → Array Nat → Nat
  | 0,_ => 1
  | count+1,weights =>
      30000*(tableLength+(Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+r.size+(r+1).size+start+2)^5+2+
      levelLoopBudget vista r tableLength (start+1) count (levelChoiceWeights vista r start weights)
def levelLoopStore (store : Store 38) (vista : Executable.Vista) (r start count : Nat) (weights : Array Nat) : Store 38 :=
  Function.update (Function.update (Function.update store 32 []) 18 (List.replicate (start+count) true)) 35
    ((Encoding.array Encoding.natural).encode (levelScan vista r start count weights))
theorem levelLoop_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 40,i.val<17 → i≠1 → store i=[])
    (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e31 : store 31=[]) (e33 : store 33=[])
    (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (r start count : Nat) (inside : start+count ≤ vista.nodes.size)
    (level : store 22=(r+1).bits) (query : store 30=r.bits)
    (indexCounter : store 18=List.replicate start true)
    (bits : List Bool) (counter : store 32=bits) (countEq : bits.length=count) :
    ∃ time ≤ levelLoopBudget vista r (store 17).length start count weights,
      Executes levelLoop store time (levelLoopStore store vista r start count weights) := by
  induction count generalizing store start weights bits with
  | zero =>
    have empty : store 32=[] := counter.trans (List.length_eq_zero_iff.mp countEq)
    obtain ⟨ran,halted⟩ := repeat_empty (32:Fin 40) levelItem store empty
    have finish : levelLoopStore store vista r start 0 weights=store := by
      simp only [levelLoopStore,levelScan,Nat.add_zero]
      rw [←empty,Function.update_eq_self,←indexCounter,Function.update_eq_self,←weightInput,Function.update_eq_self]
    exact ⟨1,by rfl,⟨1,store⟩,ran,halted,finish.symm⟩
  | succ count ih =>
    cases bits with
    | nil => simp at countEq
    | cons bit bits =>
      have bounded : start<vista.nodes.size := by omega
      let index : Fin vista.nodes.size := ⟨start,bounded⟩
      let consumed := Function.update store 32 bits
      have consumedWork (i : Fin 40) (small : i.val<17) (different : i≠1) : consumed i=[] := by
        have n32 : i≠32 := by intro same;subst i;norm_num at small
        simp [consumed,n32,work i small different]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := levelItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19]) (by simp [consumed,e20])
        (by simp [consumed,e21]) (by simp [consumed,e23]) (by simp [consumed,e24])
        (by simp [consumed,e25]) (by simp [consumed,e26]) (by simp [consumed,e31])
        (by simp [consumed,e33]) (by simp [consumed,e37]) (by simp [consumed,e38])
        vista weights length (by simp [consumed,nodeInput]) (by simp [consumed,table])
        (by simp [consumed,weightInput]) r index (by simp [consumed,level]) (by simp [consumed,query])
        (by simp [consumed,index,indexCounter])
      let nextWeights := levelChoiceWeights vista r start weights
      let middle := Function.update (Function.update consumed 35 ((Encoding.array Encoding.natural).encode nextWeights)) 18
        (List.replicate (start+1) true)
      have middleWork (i : Fin 40) (small : i.val<17) (different : i≠1) : middle i=[] := by
        have n18 : i≠18 := by intro same;subst i;norm_num at small
        have n35 : i≠35 := by intro same;subst i;norm_num at small
        simp [middle,n18,n35,consumedWork i small different]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih middle
        (by simp [middle,consumed,status]) middleWork (by simp [middle,consumed,e19])
        (by simp [middle,consumed,e20]) (by simp [middle,consumed,e21]) (by simp [middle,consumed,e23])
        (by simp [middle,consumed,e24]) (by simp [middle,consumed,e25]) (by simp [middle,consumed,e26])
        (by simp [middle,consumed,e31]) (by simp [middle,consumed,e33])
        (by simp [middle,consumed,e37]) (by simp [middle,consumed,e38])
        nextWeights (by simp [nextWeights,length]) (by simp [middle,consumed,nodeInput])
        (by simp [middle,consumed,table]) (by simp [middle]) (start+1) (by omega)
        (by simp [middle,consumed,level]) (by simp [middle,consumed,query]) (by simp [middle])
        bits (by simp [middle,consumed]) (by simpa using countEq)
      have firstRun := repeat_iteration (32:Fin 40) levelItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : levelLoopStore middle vista r (start+1) count nextWeights=
          levelLoopStore store vista r start (count+1) weights := by
        funext i
        by_cases i18 : i=18 <;> by_cases i32 : i=32 <;> by_cases i35 : i=35 <;>
          simp [levelLoopStore,levelScan,middle,consumed,nextWeights,i18,i32,i35,
            Nat.add_comm,Nat.add_left_comm]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have b1 : consumed 17=store 17 := by simp [consumed]
        have b2 : consumed 34=Encoding.vista.encode vista := by simp [consumed,nodeInput]
        have b3 : consumed 35=(Encoding.array Encoding.natural).encode weights := by simp [consumed,weightInput]
        have m1 : middle 17=store 17 := by simp [middle,consumed]
        rw [b1,b2,b3] at bodyBound
        rw [m1] at tailBound
        change bodyTime ≤ 30000*((store 17).length+(Encoding.vista.encode vista).length+
          ((Encoding.array Encoding.natural).encode weights).length+r.size+(r+1).size+start+2)^5 at bodyBound
        change _ ≤ _+2+levelLoopBudget vista r (store 17).length (start+1) count nextWeights
        omega
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def downPredRoles : Binary.PredWorkspace 32 := ⟨![22,30,2,3,4,5,6,7],by decide⟩
abbrev downItem : Routine 38 := sequence (Binary.predecessor 32 downPredRoles)
  (sequence (ofProgram (ListPrograms.copyProgram 37 36 32 4))
    (sequence levelLoop (sequence (clear 18) (sequence (clear 22) (move 37 30 22 4)))))
def downItemBudget (vista : Executable.Vista) (r tableLength : Nat) (weights : Array Nat) : Nat :=
  levelLoopBudget vista r tableLength 0 vista.nodes.size weights+
    60*((r+1).size+1)+6*vista.nodes.size+(r+1).size+6*r.size+13
theorem downItem_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 40,i.val<17 → i≠1 → store i=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e30 : store 30=[]) (e31 : store 31=[]) (e32 : store 32=[])
    (e33 : store 33=[]) (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (nodeCount : store 36=List.replicate vista.nodes.size true)
    (r : Nat) (level : store 22=(r+1).bits) :
    ∃ time ≤ downItemBudget vista r (store 17).length weights,
      Executes downItem store time
        (Function.update (Function.update store 22 r.bits) 35
          ((Encoding.array Encoding.natural).encode (Executable.propagateLevel vista weights r))) := by
  obtain ⟨predTime,predBound,a⟩ := Binary.predecessor_executes 32 downPredRoles store (r+1)
    (by simpa [downPredRoles] using level) (by
      intro i member
      fin_cases i <;> simp_all [downPredRoles])
  simp only [Nat.add_sub_cancel] at a
  let previous := Function.update store 30 r.bits
  change Executes _ store predTime previous at a
  have b := copy_executes 37 (36:Fin 40) 32 4 (by decide) (by decide) (by decide) previous
    (by simp [previous,work])
  have sourceAt : previous 36=List.replicate vista.nodes.size true := by simp [previous,nodeCount]
  have emptyAt : previous 32=[] := by simp [previous,e32]
  rw [sourceAt,emptyAt,List.append_nil,List.length_replicate] at b
  let counted := Function.update previous 32 (List.replicate vista.nodes.size true)
  have countedWork (i : Fin 40) (small : i.val<17) (different : i≠1) : counted i=[] := by
    have n30 : i≠30 := by intro same;subst i;norm_num at small
    have n32 : i≠32 := by intro same;subst i;norm_num at small
    simp [counted,previous,n30,n32,work i small different]
  obtain ⟨scanTime,scanBound,c⟩ := levelLoop_executes counted accepted tail
    (by simp [counted,previous,status]) countedWork (by simp [counted,previous,e19])
    (by simp [counted,previous,e20]) (by simp [counted,previous,e21])
    (by simp [counted,previous,e23]) (by simp [counted,previous,e24]) (by simp [counted,previous,e25])
    (by simp [counted,previous,e26]) (by simp [counted,previous,e31]) (by simp [counted,previous,e33])
    (by simp [counted,previous,e37]) (by simp [counted,previous,e38]) vista weights length
    (by simp [counted,previous,nodeInput]) (by simp [counted,previous,table])
    (by simp [counted,previous,weightInput]) r 0 vista.nodes.size (by omega)
    (by simp [counted,previous,level]) (by simp [counted,previous]) (by simp [counted,previous,e18])
    (List.replicate vista.nodes.size true) (by simp [counted]) (by simp)
  let output := (Encoding.array Encoding.natural).encode (Executable.propagateLevel vista weights r)
  let scanned := Function.update (Function.update previous 18 (List.replicate vista.nodes.size true)) 35 output
  have cs : levelLoopStore counted vista r 0 vista.nodes.size weights=scanned := by
    funext i
    by_cases i18 : i=18 <;> by_cases i32 : i=32 <;> by_cases i35 : i=35 <;>
      simp [levelLoopStore,levelScan_full,scanned,counted,previous,output,i18,i32,i35,e32]
  rw [cs] at c
  have d := clear_executes (18:Fin 40) scanned
  have scanCount : scanned 18=List.replicate vista.nodes.size true := by simp [scanned]
  rw [scanCount,List.length_replicate] at d
  let cleared := Function.update previous 35 output
  have ds : Function.update scanned 18 []=cleared := by
    funext i
    by_cases i18 : i=18 <;> by_cases i35 : i=35 <;> simp [scanned,cleared,previous,i18,i35,e18]
  rw [ds] at d
  have e := clear_executes (22:Fin 40) cleared
  have oldLevel : cleared 22=(r+1).bits := by simp [cleared,previous,level]
  rw [oldLevel,Encoding.bits_length] at e
  let erased := Function.update cleared 22 []
  have f := move_executes 37 (30:Fin 40) 22 4 (by decide) (by decide) (by decide) erased
    (by simp [erased,cleared,previous,work])
  have source : erased 30=r.bits := by simp [erased,cleared,previous]
  have target : erased 22=[] := by simp [erased]
  rw [source,target,List.append_nil,Encoding.bits_length] at f
  have fs : Function.update (Function.update erased 22 r.bits) 30 []=
      Function.update (Function.update store 22 r.bits) 35 output := by
    funext i
    by_cases i22 : i=22 <;> by_cases i30 : i=30 <;> by_cases i35 : i=35 <;>
      simp [erased,cleared,previous,i22,i30,i35,e30]
  rw [fs] at f
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  have sameTable : counted 17=store 17 := by simp [counted,previous]
  rw [sameTable] at scanBound
  unfold downItemBudget
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev downLoop : Routine 38 := forEach 39 downItem
def downLoopBudget (vista : Executable.Vista) (tableLength : Nat) : Nat → Array Nat → Nat
  | 0,_ => 1
  | rounds+1,weights => downItemBudget vista rounds tableLength weights+2+
      downLoopBudget vista tableLength rounds (Executable.propagateLevel vista weights rounds)
def downLoopStore (store : Store 38) (vista : Executable.Vista) (rounds : Nat) (weights : Array Nat) : Store 38 :=
  Function.update (Function.update (Function.update store 39 []) 22 []) 35
    ((Encoding.array Encoding.natural).encode (Executable.propagateDown vista rounds weights))
theorem downLoop_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 40,i.val<17 → i≠1 → store i=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e30 : store 30=[]) (e31 : store 31=[]) (e32 : store 32=[])
    (e33 : store 33=[]) (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (nodeCount : store 36=List.replicate vista.nodes.size true)
    (rounds : Nat) (level : store 22=rounds.bits)
    (bits : List Bool) (counter : store 39=bits) (countEq : bits.length=rounds) :
    ∃ time ≤ downLoopBudget vista (store 17).length rounds weights,
      Executes downLoop store time (downLoopStore store vista rounds weights) := by
  induction rounds generalizing store weights bits with
  | zero =>
    have empty : store 39=[] := counter.trans (List.length_eq_zero_iff.mp countEq)
    have levelEmpty : store 22=[] := level
    obtain ⟨ran,halted⟩ := repeat_empty (39:Fin 40) downItem store empty
    have finish : downLoopStore store vista 0 weights=store := by
      change Function.update (Function.update (Function.update store 39 []) 22 []) 35
        ((Encoding.array Encoding.natural).encode weights)=store
      funext i
      by_cases i22 : i=22 <;> by_cases i35 : i=35 <;> by_cases i39 : i=39 <;>
        simp [i22,i35,i39,empty,levelEmpty,weightInput]
    exact ⟨1,by rfl,⟨1,store⟩,ran,halted,finish.symm⟩
  | succ rounds ih =>
    cases bits with
    | nil => simp at countEq
    | cons bit bits =>
      let consumed := Function.update store 39 bits
      have consumedWork (i : Fin 40) (small : i.val<17) (different : i≠1) : consumed i=[] := by
        have n39 : i≠39 := by intro same;subst i;norm_num at small
        simp [consumed,n39,work i small different]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := downItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e18]) (by simp [consumed,e19])
        (by simp [consumed,e20]) (by simp [consumed,e21]) (by simp [consumed,e23]) (by simp [consumed,e24])
        (by simp [consumed,e25]) (by simp [consumed,e26]) (by simp [consumed,e30]) (by simp [consumed,e31])
        (by simp [consumed,e32]) (by simp [consumed,e33]) (by simp [consumed,e37]) (by simp [consumed,e38])
        vista weights length (by simp [consumed,nodeInput]) (by simp [consumed,table])
        (by simp [consumed,weightInput]) (by simp [consumed,nodeCount]) rounds (by simp [consumed,level])
      let nextWeights := Executable.propagateLevel vista weights rounds
      let middle := Function.update (Function.update consumed 22 rounds.bits) 35
        ((Encoding.array Encoding.natural).encode nextWeights)
      have middleWork (i : Fin 40) (small : i.val<17) (different : i≠1) : middle i=[] := by
        have n22 : i≠22 := by intro same;subst i;norm_num at small
        have n35 : i≠35 := by intro same;subst i;norm_num at small
        simp [middle,n22,n35,consumedWork i small different]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih middle
        (by simp [middle,consumed,status]) middleWork (by simp [middle,consumed,e18])
        (by simp [middle,consumed,e19]) (by simp [middle,consumed,e20]) (by simp [middle,consumed,e21])
        (by simp [middle,consumed,e23]) (by simp [middle,consumed,e24]) (by simp [middle,consumed,e25])
        (by simp [middle,consumed,e26]) (by simp [middle,consumed,e30]) (by simp [middle,consumed,e31])
        (by simp [middle,consumed,e32]) (by simp [middle,consumed,e33])
        (by simp [middle,consumed,e37]) (by simp [middle,consumed,e38]) nextWeights
        (by simpa only [nextWeights,Executable.propagateLevel_size] using length)
        (by simp [middle,consumed,nodeInput]) (by simp [middle,consumed,table]) (by simp [middle])
        (by simp [middle,consumed,nodeCount]) (by simp [middle]) bits (by simp [middle,consumed])
        (by simpa using countEq)
      have firstRun := repeat_iteration (39:Fin 40) downItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : downLoopStore middle vista rounds nextWeights=downLoopStore store vista (rounds+1) weights := by
        funext i
        by_cases i22 : i=22 <;> by_cases i35 : i=35 <;> by_cases i39 : i=39 <;>
          simp [downLoopStore,Executable.propagateDown_succ,middle,consumed,nextWeights,i22,i35,i39]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have b17 : consumed 17=store 17 := by simp [consumed]
        have m17 : middle 17=store 17 := by simp [middle,consumed]
        rw [b17] at bodyBound
        rw [m17] at tailBound
        change _ ≤ downItemBudget vista rounds (store 17).length weights+2+
          downLoopBudget vista (store 17).length rounds nextWeights
        omega
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem levelScan_encoded_bound (vista : Executable.Vista) (r start count : Nat) (weights : Array Nat)
    (sized : weights.size=vista.nodes.size) (inside : start+count ≤ vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (levelScan vista r start count weights)).length ≤
      8*(((Encoding.array Encoding.natural).encode weights).length+1)^2 := by
  let L := ((Encoding.array Encoding.natural).encode weights).length
  let indices := (List.range' start count).filter (fun i=>(vista.node i).level==r)
  have distinct : indices.Nodup := (List.nodup_range' (s:=start) (n:=count)).filter _
  have atLevel (i : Nat) (member : i∈indices) : i∈Executable.levelNodes vista r := by
    obtain ⟨inRange,selected⟩ := List.mem_filter.mp member
    have range := List.mem_range'.mp inRange
    apply (Executable.mem_levelNodes vista r i).mpr
    exact ⟨by omega,by simpa using selected⟩
  have values (i : Nat) : weights[i]?.getD 0 ≤ 2^L :=
    Nat.le_of_lt (Nat.size_le.mp (Encoding.naturalArray_entry_size_le weights i))
  have bits (i : Nat) : ((levelScan vista r start count weights)[i]?.getD 0).size ≤
      L+1+(vista.nodes.size+1).size := by
    rw [levelScan_eq_updateNodes]
    have bound := Executable.updateNodes_value_bound vista r indices weights sized distinct atLevel (2^L) values i
    have high : 2^L*(vista.nodes.size+1) < 2^(L+1+(vista.nodes.size+1).size) := by
      calc
        _ < 2^(L+1)*(vista.nodes.size+1) := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega)
        _ ≤ 2^(L+1)*2^(vista.nodes.size+1).size := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_size_self _))
        _ = _ := (pow_add _ _ _).symm
    exact Nat.size_le.mpr (bound.trans_lt high)
  have total := Encoding.naturalArray_length_le_bitWidth (levelScan vista r start count weights)
    (L+1+(vista.nodes.size+1).size) (by
      intro value member
      obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp member
      have inArray : i<(levelScan vista r start count weights).size := by simpa using hi
      simpa [Array.getElem?_eq_getElem inArray,←eq] using bits i)
  rw [levelScan_size,sized] at total
  have countBound := Encoding.array_size_le_length Encoding.natural weights
    (by intro value _;rw [Encoding.natural_length];omega)
  change weights.size ≤ L at countBound
  rw [sized] at countBound
  have sizeN : vista.nodes.size.size ≤ vista.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have sizeNext : (vista.nodes.size+1).size ≤ vista.nodes.size+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have payload := Nat.mul_le_mul countBound
    (show 2*(L+1+(vista.nodes.size+1).size)+1 ≤ 4*L+5 by omega)
  change _ ≤ 8*(L+1)^2
  nlinarith only [total,payload,sizeN,countBound,Nat.zero_le L]
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem levelLoopBudget_bound (vista : Executable.Vista) (r tableLength start count : Nat)
    (weights : Array Nat) (width : Nat)
    (prefixBound : ∀ j ≤ count,
      ((Encoding.array Encoding.natural).encode (levelScan vista r start j weights)).length ≤ width) :
    levelLoopBudget vista r tableLength start count weights ≤
      count*(30000*(tableLength+(Encoding.vista.encode vista).length+width+
        r.size+(r+1).size+start+count+2)^5+2)+1 := by
  induction count generalizing start weights with
  | zero => simp [levelLoopBudget]
  | succ count ih =>
    have tailPrefix (j : Nat) (small : j ≤ count) :
        ((Encoding.array Encoding.natural).encode
          (levelScan vista r (start+1) j (levelChoiceWeights vista r start weights))).length ≤ width := by
      exact prefixBound (j+1) (by omega)
    have tail := ih (start+1) (levelChoiceWeights vista r start weights) tailPrefix
    have initial := prefixBound 0 (by omega)
    change ((Encoding.array Encoding.natural).encode weights).length ≤ width at initial
    let base := tableLength+(Encoding.vista.encode vista).length+width+r.size+(r+1).size+start+(count+1)+2
    have headBound : 30000*(tableLength+(Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+r.size+(r+1).size+start+2)^5 ≤ 30000*base^5 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [base];omega) 5)
    have sameBase : tableLength+(Encoding.vista.encode vista).length+width+
        r.size+(r+1).size+(start+1)+count+2=base := by dsimp only [base];omega
    rw [sameBase] at tail
    change _+2+levelLoopBudget vista r tableLength (start+1) count (levelChoiceWeights vista r start weights) ≤
      (count+1)*(30000*base^5+2)+1
    simp only [Nat.add_mul,Nat.one_mul]
    omega
theorem levelLoopBudget_polynomial (vista : Executable.Vista) (r tableLength start count : Nat)
    (weights : Array Nat) (sized : weights.size=vista.nodes.size) (inside : start+count ≤ vista.nodes.size) :
    levelLoopBudget vista r tableLength start count weights ≤
      count*(30000*(tableLength+(Encoding.vista.encode vista).length+
        8*(((Encoding.array Encoding.natural).encode weights).length+1)^2+
        r.size+(r+1).size+vista.nodes.size+2)^5+2)+1 := by
  have prefixes (j : Nat) (small : j ≤ count) :
      ((Encoding.array Encoding.natural).encode (levelScan vista r start j weights)).length ≤
        8*(((Encoding.array Encoding.natural).encode weights).length+1)^2 :=
    levelScan_encoded_bound vista r start j weights sized (by omega)
  apply (levelLoopBudget_bound vista r tableLength start count weights _ prefixes).trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
def downUniform (vista : Executable.Vista) (tableLength width : Nat) : Nat :=
  vista.nodes.size*(30000*(tableLength+(Encoding.vista.encode vista).length+
    8*(width+1)^2+3*vista.nodes.size+3)^5+2)+1+80*(vista.nodes.size+1)
theorem downItemBudget_uniform (vista : Executable.Vista) (r tableLength : Nat) (weights : Array Nat)
    (width : Nat) (sized : weights.size=vista.nodes.size) (below : r<vista.nodes.size)
    (codeBound : ((Encoding.array Encoding.natural).encode weights).length ≤ width) :
    downItemBudget vista r tableLength weights ≤ downUniform vista tableLength width := by
  have loop := levelLoopBudget_polynomial vista r tableLength 0 vista.nodes.size weights sized (by omega)
  have sz : r.size ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
  have sn : (r+1).size ≤ r+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have raised : (((Encoding.array Encoding.natural).encode weights).length+1)^2 ≤ (width+1)^2 :=
    Nat.pow_le_pow_left (by omega) 2
  have inner : tableLength+(Encoding.vista.encode vista).length+
      8*(((Encoding.array Encoding.natural).encode weights).length+1)^2+
      r.size+(r+1).size+vista.nodes.size+2 ≤
      tableLength+(Encoding.vista.encode vista).length+8*(width+1)^2+3*vista.nodes.size+3 := by omega
  have bounded := loop.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left inner 5)) 2)) 1)
  unfold downItemBudget downUniform
  omega
theorem downLoopBudget_uniform (vista : Executable.Vista) (tableLength rounds : Nat) (weights : Array Nat)
    (width : Nat) (sized : weights.size=vista.nodes.size) (depth : rounds ≤ vista.nodes.size)
    (prefixBound : ∀ levels : List Nat,levels.length ≤ rounds →
      ((Encoding.array Encoding.natural).encode (levels.foldl (Executable.propagateLevel vista) weights)).length ≤ width) :
    downLoopBudget vista tableLength rounds weights ≤ rounds*(downUniform vista tableLength width+2)+1 := by
  induction rounds generalizing weights with
  | zero => simp [downLoopBudget]
  | succ rounds ih =>
    have initial := prefixBound [] (by simp)
    change ((Encoding.array Encoding.natural).encode weights).length ≤ width at initial
    have headBound := downItemBudget_uniform vista rounds tableLength weights width sized (by omega) initial
    have tailBound := ih (Executable.propagateLevel vista weights rounds)
      ((Executable.propagateLevel_size vista rounds weights).trans sized) (by omega) (by
        intro levels short
        exact prefixBound (rounds::levels) (by simp only [List.length_cons];omega))
    change downItemBudget vista rounds tableLength weights+2+
      downLoopBudget vista tableLength rounds (Executable.propagateLevel vista weights rounds) ≤ _
    simp only [Nat.add_mul,Nat.one_mul]
    omega
theorem downLoopBudget_polynomial (vista : Executable.Vista) (tableLength rounds : Nat) (weights : Array Nat)
    (sized : weights.size=vista.nodes.size) (depth : rounds ≤ vista.nodes.size) :
    downLoopBudget vista tableLength rounds weights ≤
      rounds*(downUniform vista tableLength
        (5*(((Encoding.array Encoding.natural).encode weights).length+1)^3)+2)+1 := by
  apply downLoopBudget_uniform vista tableLength rounds weights _ sized depth
  intro levels short
  exact Executable.propagateLevels_encoded_polynomial vista weights levels sized (short.trans depth)
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def downStageRoles : Fin 40 ↪ Fin 44 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 44=>r.val) equal)⟩
abbrev downStage : Routine 42 := relocate downLoop downStageRoles
def downStageStore (store : Store 42) (vista : Executable.Vista) (rounds : Nat) (weights : Array Nat) : Store 42 :=
  Function.update (Function.update (Function.update store 39 []) 22 []) 35
    ((Encoding.array Encoding.natural).encode (Executable.propagateDown vista rounds weights))
theorem downStage_executes (store : Store 42) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 44,i.val<17 → i≠1 → store i=[])
    (empty : ∀ i∈([18,19,20,21,23,24,25,26,30,31,32,33,37,38] : List (Fin 44)),store i=[])
    (vista : Executable.Vista) (weights : Array Nat) (sized : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (nodeCount : store 36=List.replicate vista.nodes.size true)
    (rounds : Nat) (level : store 22=rounds.bits) (counter : store 39=List.replicate rounds true)
    (depth : rounds ≤ vista.nodes.size) :
    ∃ time ≤ rounds*(downUniform vista (store 17).length
        (5*(((Encoding.array Encoding.natural).encode weights).length+1)^3)+2)+1,
      Executes downStage store time (downStageStore store vista rounds weights) := by
  let localStore : Store 38 := store ∘ downStageRoles
  have localWork (i : Fin 40) (small : i.val<17) (different : i≠1) : localStore i=[] := by
    apply work (downStageRoles i) small
    intro same;apply different
    exact Fin.ext (congrArg (fun j:Fin 44=>j.val) same)
  obtain ⟨time,bounded,body⟩ := downLoop_executes localStore accepted tail status localWork
    (empty 18 (by simp)) (empty 19 (by simp)) (empty 20 (by simp)) (empty 21 (by simp))
    (empty 23 (by simp)) (empty 24 (by simp)) (empty 25 (by simp)) (empty 26 (by simp))
    (empty 30 (by simp)) (empty 31 (by simp)) (empty 32 (by simp)) (empty 33 (by simp))
    (empty 37 (by simp)) (empty 38 (by simp)) vista weights sized nodeInput table weightInput nodeCount
    rounds level (List.replicate rounds true) counter (by simp)
  have tableAt : localStore 17=store 17 := rfl
  rw [tableAt] at bounded
  refine ⟨time,bounded.trans (downLoopBudget_polynomial vista (store 17).length rounds weights sized depth),?_⟩
  apply relocate_executes_frame downLoop downStageRoles _ _ _ _ time rfl _ _ body
  · intro i;fin_cases i <;> simp [downStageStore,downLoopStore,localStore,downStageRoles]
  · intro i outside
    have n22 : i≠22 := by intro same;subst i;exact outside 22 rfl
    have n35 : i≠35 := by intro same;subst i;exact outside 35 rfl
    have n39 : i≠39 := by intro same;subst i;exact outside 39 rfl
    simp [downStageStore,n22,n35,n39]
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
theorem scan_potential (anchor start : Nat) (nodes : List Executable.Node) (values : List Nat) (weights : Array Nat) :
    ((Encoding.array Encoding.natural).encode (assignScan anchor start nodes values weights)).length+
      (Encoding.sequence Encoding.natural (remainingValues anchor nodes values)).length ≤
    ((Encoding.array Encoding.natural).encode weights).length+(Encoding.sequence Encoding.natural values).length := by
  induction nodes generalizing start values weights with
  | nil => rfl
  | cons node nodes ih =>
    have first := chosen_potential node anchor weights start values
    have rest := ih (start+1) (chosenValues node anchor values) (chosenWeights node anchor weights start values)
    rw [assignScan_cons]
    change ((Encoding.array Encoding.natural).encode
      (assignScan anchor (start+1) nodes (chosenValues node anchor values) (chosenWeights node anchor weights start values))).length+
      (Encoding.sequence Encoding.natural (remainingValues anchor nodes (chosenValues node anchor values))).length ≤ _
    omega
theorem assigned_encoded_length (vista : Executable.Vista) (anchor : Nat) (values : Array Nat) :
    ((Encoding.array Encoding.natural).encode (assigned vista anchor values)).length ≤
      ((Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0)).length+
        (Encoding.sequence Encoding.natural values.toList).length := by
  have bound := scan_potential anchor 0 vista.nodes.toList values.toList (Array.replicate vista.nodes.size 0)
  rw [assignScan_vista] at bound
  exact Nat.le_trans (Nat.le_add_right _ _) bound
theorem remainingValues_encoded_length (anchor : Nat) (nodes : List Executable.Node) (values : List Nat) :
    (Encoding.sequence Encoding.natural (remainingValues anchor nodes values)).length ≤
      (Encoding.sequence Encoding.natural values).length := by
  induction nodes generalizing values with
  | nil => rfl
  | cons node nodes ih =>
    have rest := ih (chosenValues node anchor values)
    have chosen : (Encoding.sequence Encoding.natural (chosenValues node anchor values)).length ≤
        (Encoding.sequence Encoding.natural values).length := by
      by_cases selected : node.level=anchor
      · cases values <;> simp [chosenValues,selected,availableValues,Encoding.sequence]
      · simp [chosenValues,selected]
    exact rest.trans chosen
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def propagationReadyFile (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : Store 42 :=
  Function.update (propagationSetupFile anchor vista values) 41 (List.replicate anchor true)
def propagationDoneFile (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : Store 42 :=
  fun i=>if i=1 then [true] else if i=17 then
    Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
    else if i=34 then Encoding.vista.encode vista
    else if i=35 then (Encoding.array Encoding.natural).encode (Executable.propagateWeights vista anchor values)
    else if i=36 then List.replicate vista.nodes.size true
    else if i=40 then List.replicate vista.nodes.size true else if i=42 then anchor.bits else []
abbrev propagatePrepared : Routine 42 := sequence anchorStage (sequence prepareDown downStage)
def preparedBudget (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : Nat :=
  let tableLength := (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length
  let zerosLength := ((Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0)).length
  let valuesLength := (Encoding.sequence Encoding.natural values.toList).length
  vista.nodes.size*(9000*(tableLength+zerosLength+valuesLength+anchor.size+vista.nodes.size+1)^4+2)+1+
    6*vista.nodes.size+valuesLength+6*anchor.size+6*anchor+16+
    (anchor*(downUniform vista tableLength
      (5*(((Encoding.array Encoding.natural).encode (assigned vista anchor values)).length+1)^3)+2)+1)+2
theorem propagatePrepared_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time ≤ preparedBudget anchor vista values,
      Executes propagatePrepared (propagationReadyFile anchor vista values) time
        (propagationDoneFile anchor vista values) := by
  let ready := propagationReadyFile anchor vista values
  have work (i : Fin 44) (small : i.val<17) (different : i≠1) : ready i=[] := by
    fin_cases i
    all_goals first | (exact absurd small (by decide)) | (exact absurd rfl different) | rfl
  obtain ⟨anchorTime,anchorBound,a⟩ := anchorStage_executes ready true [] rfl work rfl rfl rfl rfl
    vista anchor values rfl rfl rfl rfl rfl
  let anchored := anchorStageStore ready vista anchor values
  have b := prepareDown_executes anchored anchor vista.nodes.size
    (by simp [anchored,anchorStageStore])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile,propagationInputFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile,propagationInputFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile,propagationInputFile])
    (by simp [anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile,propagationInputFile])
  let prepared := downSetupStore anchored anchor vista.nodes.size
  have preparedWork (i : Fin 44) (small : i.val<17) (different : i≠1) : prepared i=[] := by
    fin_cases i
    all_goals first | (exact absurd small (by decide)) | (exact absurd rfl different) | rfl
  have empty (i : Fin 44) (member : i∈([18,19,20,21,23,24,25,26,30,31,32,33,37,38] : List (Fin 44))) :
      prepared i=[] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨downTime,downBound,c⟩ := downStage_executes prepared true []
    (by simp [prepared,downSetupStore,anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile])
    preparedWork empty vista (assigned vista anchor values)
    (by simp only [assigned,Executable.assignEntries_size,Array.size_replicate])
    (by simp [prepared,downSetupStore,anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile,propagationInputFile])
    (by simp [prepared,downSetupStore,anchored,anchorStageStore,ready,propagationReadyFile,propagationSetupFile])
    (by simp [prepared,downSetupStore,anchored,anchorStageStore])
    (by simp [prepared,downSetupStore]) anchor (by simp [prepared,downSetupStore])
    (by simp [prepared,downSetupStore]) fits
  have result : downStageStore prepared vista anchor (assigned vista anchor values)=
      propagationDoneFile anchor vista values := by
    funext i
    fin_cases i <;> simp [downStageStore,prepared,downSetupStore,anchored,anchorStageStore,
      ready,propagationReadyFile,propagationSetupFile,propagationInputFile,propagationDoneFile,
      Executable.propagateWeights_eq_fold,assigned]
  rw [result] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have rest := remainingValues_encoded_length anchor vista.nodes.toList values.toList
  have countSource : ready 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom := rfl
  have zeroSource : ready 35=(Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0) := rfl
  have valueSource : ready 36=Encoding.sequence Encoding.natural values.toList := rfl
  have sameTable : prepared 17=ready 17 := by simp [prepared,downSetupStore,anchored,anchorStageStore]
  have remainder : anchored 36=Encoding.sequence Encoding.natural (remainingValues anchor vista.nodes.toList values.toList) := by
    simp [anchored,anchorStageStore]
  rw [countSource,zeroSource,valueSource] at anchorBound
  rw [sameTable,countSource] at downBound
  rw [remainder]
  dsimp only [preparedBudget]
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def propagationOutputWord (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : List Bool :=
  (Encoding.array Encoding.natural).encode (Executable.propagateWeights vista anchor values)
def propagationCleanup : List (Fin 44) := [1,17,34,36,40,42]
abbrev finishPropagation : Routine 42 := sequence (clearRegisters propagationCleanup) (move 41 35 1 43)
theorem finishPropagation_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    ∃ time ≤ 10*((Encoding.vista.encode vista).length+
        (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length+
        2*vista.nodes.size+anchor.size+(propagationOutputWord anchor vista values).length+4),
      Executes finishPropagation (propagationDoneFile anchor vista values) time
        (outputStore 42 (propagationOutputWord anchor vista values)) := by
  let store := propagationDoneFile anchor vista values
  let table := Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  let limit := (Encoding.vista.encode vista).length+table.length+2*vista.nodes.size+anchor.size+1
  have bounded (i : Fin 44) (member : i∈propagationCleanup) : (store i).length ≤ limit := by
    simp only [propagationCleanup,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [store,propagationDoneFile,limit,table,Encoding.bits_length] <;> omega
  obtain ⟨clearTime,clearBound,a⟩ := DagValidation.clear_selected_executes propagationCleanup store limit bounded
  let word := propagationOutputWord anchor vista values
  let cleaned : Store 42 := fun i=>if i=35 then word else []
  have cleared : clearedStore propagationCleanup store=cleaned := by
    funext i
    fin_cases i <;> simp [clearedStore,propagationCleanup,store,propagationDoneFile,cleaned,word,propagationOutputWord]
  rw [cleared] at a
  have b := move_executes 41 (35:Fin 44) 1 43 (by decide) (by decide) (by decide) cleaned (by simp [cleaned])
  have source : cleaned 35=word := by simp [cleaned]
  have target : cleaned 1=[] := by simp [cleaned]
  rw [source,target,List.append_nil] at b
  have result : Function.update (Function.update cleaned 1 word) 35 []=outputStore 42 word := by
    funext i
    by_cases i1 : i=1 <;> by_cases i35 : i=35 <;> simp [cleaned,outputStore,i1,i35]
  rw [result] at b
  refine ⟨_,?_,a.sequence b⟩
  change clearTime ≤ 6*(limit+2) at clearBound
  dsimp only [limit,table] at clearBound
  dsimp only [word]
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def bitLookup (extra : Nat) (roles : Fin 7 ↪ Fin (extra+7)) : Routine (extra+5):=
  sequence (Lookup.preservingLookup extra roles)
    (branchRoutine (roles 3) (skip (extra+5)) (pushBit (roles 2) false))
theorem bitLookup_executes (extra : Nat) (roles : Fin 7 ↪ Fin (extra+7))
    (store : Store (extra+5))
    (e4 : store (roles 4)=[]) (e5 : store (roles 5)=[]) (e6 : store (roles 6)=[]) :
    ∃ time ≤ 6*(store (roles 0)).length+7*(store (roles 1)).length+16,
      Executes (bitLookup extra roles) store time
        (Function.update store (roles 2)
          (RealizabilityVerifier.BitGraph.bitAt (store (roles 0)) (store (roles 1)).length::store (roles 2))):=by
  have reading:=Lookup.preservingLookup_executes extra roles store e4 e5 e6
  have bound:=Lookup.lookupCost_le (store (roles 0)) (store (roles 1))
  let selected:=(store (roles 0))[(store (roles 1)).length]?
  let ready:=Function.update (Function.update store (roles 2) (selected.toList++store (roles 2)))
    (roles 3) (selected.isSome::store (roles 3))
  cases found : selected with
  | none=>
    have result : Function.update ready (roles 3) (store (roles 3))=store:=by
      simp [ready,found,Function.update_eq_self]
    have body:=pushBit_executes (roles 2) false store
    have branched:=branch_executes_false (roles 3) (skip (extra+5)) (pushBit (roles 2) false)
      ready _ (store (roles 3)) 1 (by simp [ready,found]) (by rw [result];exact body)
    refine ⟨Lookup.lookupCost (store (roles 0)) (store (roles 1))+1+(1+1),by omega,?_⟩
    have actual : RealizabilityVerifier.BitGraph.bitAt (store (roles 0)) (store (roles 1)).length=false:=by
      change selected.getD false=false
      rw [found]
      rfl
    rw [actual]
    exact reading.sequence branched
  | some bit=>
    let result:=Function.update store (roles 2) (bit::store (roles 2))
    have restored : Function.update ready (roles 3) (store (roles 3))=result:=by
      funext r
      by_cases atFlag : r=roles 3
      · subst r;simp [ready,result,roles.injective.eq_iff]
      · simp [ready,result,found,Function.update_apply,atFlag]
    have branched:=branch_executes_true (roles 3) (skip (extra+5)) (pushBit (roles 2) false)
      ready result (store (roles 3)) 0 (by simp [ready,found])
      (by rw [restored];exact Routine.skip_executes result)
    refine ⟨Lookup.lookupCost (store (roles 0)) (store (roles 1))+1+(1+0),by omega,?_⟩
    have actual : RealizabilityVerifier.BitGraph.bitAt (store (roles 0)) (store (roles 1)).length=bit:=by
      change selected.getD false=bit
      rw [found]
      rfl
    rw [actual]
    exact reading.sequence branched
end Counting.StackMachine.RealizabilityCheck
end


