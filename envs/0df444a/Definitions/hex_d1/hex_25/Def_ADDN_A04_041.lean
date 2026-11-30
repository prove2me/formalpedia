-- Prove2me | Definitions.hex_d1.hex_25.Def_ADDN_A04_041
-- name    : ADDN_A04_041
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:26:50.048869+00:00
-- url     : https://prove2.me/theorems/d125d453-eff2-5a0f-92bb-a9fdfad0ac8c
-- title:
--   ADDN library part A04_041
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagComparePrepare`, `Counting.StackRealizabilityActiveItem`, `Counting.StackRealizabilityActiveLoop`, `Counting.StackRealizabilityActiveVector`, `Counting.StackRealizabilityInitialPrefix`, `Counting.StackRealizabilityInitialChecked`, `Counting.DagCanonicalPrefixBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_018`, `Definitions.Def_ADDN_A03_035`, `Definitions.Def_ADDN_A03_043`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ed.hex_df.Def_ADDN_A03_018
import Definitions.hex_89.hex_e2.Def_ADDN_A03_035
import Definitions.hex_f3.hex_17.Def_ADDN_A03_043

section
namespace Counting.StackMachine.DagUpdate.Key
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def prepareKeys : Routine 62 := sequence encodeKey
  (sequence (move 61 3 50 49) (sequence (move 61 1 0 49)
    (sequence encodeKey (move 61 3 51 49))))
def preparedKeys (store : Store 62) (left right : Executable.Node) : Store 62 :=
  Function.update (Function.update (Function.update (Function.update store 0 []) 1 [])
    50 (Encoding.sequence Encoding.natural left.key)) 51 (Encoding.sequence Encoding.natural right.key)
def prepareKeysCost (left right : Executable.Node) : Nat :=
  keyBudget left+keyBudget right+
    6*((Encoding.sequence Encoding.natural left.key).length+(Encoding.node.encode right).length+
      (Encoding.sequence Encoding.natural right.key).length)+16
theorem prepareKeys_executes (store : Store 62) (left right : Executable.Node)
    (leftAt : store 0=Encoding.node.encode left) (rightAt : store 1=Encoding.node.encode right)
    (empty : ∀ r : Fin 64,r=3 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) → store r=[]) :
    Executes prepareKeys store (prepareKeysCost left right) (preparedKeys store left right) := by
  have first := encodeKey_executes store left leftAt (by
    intro r allowed
    apply empty r
    rcases allowed with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · subst r;decide)
  let encodedLeft := Function.update (Function.update store 0 []) 3 (Encoding.sequence Encoding.natural left.key)
  have save := move_executes 61 (3:Fin 64) 50 49 (by decide) (by decide) (by decide)
    encodedLeft (by simp [encodedLeft,empty])
  have leftKey : encodedLeft 3=Encoding.sequence Encoding.natural left.key := by simp [encodedLeft]
  have firstTarget : encodedLeft 50=[] := by simp [encodedLeft,empty]
  rw [leftKey,firstTarget,List.append_nil] at save
  let saved := Function.update (Function.update encodedLeft 50 (Encoding.sequence Encoding.natural left.key)) 3 []
  have load := move_executes 61 (1:Fin 64) 0 49 (by decide) (by decide) (by decide)
    saved (by simp [saved,encodedLeft,empty])
  have secondNode : saved 1=Encoding.node.encode right := by simp [saved,encodedLeft,rightAt]
  have secondTarget : saved 0=[] := by simp [saved,encodedLeft]
  rw [secondNode,secondTarget,List.append_nil] at load
  let loaded := Function.update (Function.update saved 0 (Encoding.node.encode right)) 1 []
  have second := encodeKey_executes loaded right (by simp [loaded]) (by
    intro r allowed
    have n0 : r≠0:=by rintro rfl;revert allowed;decide
    have n1 : r≠1:=by rintro rfl;revert allowed;decide
    have n50 : r≠50:=by rintro rfl;revert allowed;decide
    by_cases r3 : r=3
    · subst r3;simp [loaded,saved]
    simp only [loaded,saved,encodedLeft,Function.update_of_ne n0,Function.update_of_ne n1,
      Function.update_of_ne n50,Function.update_of_ne r3]
    apply empty r
    rcases allowed with h|h|h
    · exact absurd h r3
    · exact Or.inr (Or.inl h)
    · subst r;decide)
  let encodedRight := Function.update (Function.update loaded 0 []) 3 (Encoding.sequence Encoding.natural right.key)
  have saveRight := move_executes 61 (3:Fin 64) 51 49 (by decide) (by decide) (by decide)
    encodedRight (by simp [encodedRight,loaded,saved,encodedLeft,empty])
  have rightKey : encodedRight 3=Encoding.sequence Encoding.natural right.key := by simp [encodedRight]
  have lastTarget : encodedRight 51=[] := by simp [encodedRight,loaded,saved,encodedLeft,empty]
  rw [rightKey,lastTarget,List.append_nil] at saveRight
  have final : Function.update (Function.update encodedRight 51 (Encoding.sequence Encoding.natural right.key)) 3 []=
      preparedKeys store left right := by
    funext r
    by_cases r3:r=3
    · subst r3;simp [preparedKeys,empty 3 (Or.inl rfl)]
    by_cases r51:r=51
    · subst r51;simp [preparedKeys]
    by_cases r0:r=0
    · subst r0;simp [preparedKeys,encodedRight]
    by_cases r1:r=1
    · subst r1;simp [preparedKeys,encodedRight,loaded]
    by_cases r50:r=50
    · subst r50;simp [preparedKeys,encodedRight,loaded,saved]
    simp only [preparedKeys,encodedRight,loaded,saved,encodedLeft,Function.update_of_ne r3,Function.update_of_ne r51,
      Function.update_of_ne r0,Function.update_of_ne r1,Function.update_of_ne r50]
  rw [final] at saveRight
  have run:=first.sequence (save.sequence (load.sequence (second.sequence saveRight)))
  have retime : ∀ t,Executes prepareKeys store t (preparedKeys store left right) → ∀ t',t=t' →
      Executes prepareKeys store t' (preparedKeys store left right):=fun t h t' e=>e ▸ h
  refine retime _ run _ ?_
  dsimp only [prepareKeysCost];omega
end Counting.StackMachine.DagUpdate.Key
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def activeNewRoles : Fin 7 ↪ Fin 14:=⟨![0,3,5,9,10,11,12],by decide⟩
def activeOldRoles : Fin 7 ↪ Fin 14:=⟨![1,3,6,9,10,11,12],by decide⟩
def activeOutsideRoles : Fin 7 ↪ Fin 14:=⟨![2,3,7,9,10,11,12],by decide⟩
def activeFlagRegisters : Fin 3 → Fin 14:=![5,6,7]
def activeFlagCells : List (Fin 14):=[5,6,7]
def activeItem : Routine 12:=sequence (bitLookup 7 activeNewRoles)
  (sequence (bitLookup 7 activeOldRoles)
    (sequence (bitLookup 7 activeOutsideRoles)
      (sequence (GraphExpr.compile activeFlagRegisters 8 GraphExpr.active)
        (sequence (clearRegisters activeFlagCells) (pushBit 3 true)))))
def activeBit (newBits oldBits outsideBits : List Bool) (index : Nat) : Bool:=
  RealizabilityVerifier.BitGraph.bitAt newBits index ||
  RealizabilityVerifier.BitGraph.bitAt oldBits index ||
  RealizabilityVerifier.BitGraph.bitAt outsideBits index
def activeItemStore (store : Store 12) : Store 12:=
  Function.update (Function.update store 8
    (activeBit (store 0) (store 1) (store 2) (store 3).length::store 8)) 3 (true::store 3)
theorem activeItem_executes (store : Store 12)
    (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) :
    ∃ time ≤ 100*((store 0).length+(store 1).length+(store 2).length+(store 3).length+1),
      Executes activeItem store time (activeItemStore store):=by
  let a:=RealizabilityVerifier.BitGraph.bitAt (store 0) (store 3).length
  let b:=RealizabilityVerifier.BitGraph.bitAt (store 1) (store 3).length
  let c:=RealizabilityVerifier.BitGraph.bitAt (store 2) (store 3).length
  obtain ⟨ta,ba,ra⟩:=bitLookup_executes 7 activeNewRoles store e10 e11 e12
  change ta≤6*(store 0).length+7*(store 3).length+16 at ba
  change Executes (bitLookup 7 activeNewRoles) store ta (Function.update store 5 (a::store 5)) at ra
  rw [e5] at ra
  let sa:=Function.update store 5 [a]
  obtain ⟨tb,bb,rb⟩:=bitLookup_executes 7 activeOldRoles sa
    (by simp [sa,activeOldRoles,e10]) (by simp [sa,activeOldRoles,e11]) (by simp [sa,activeOldRoles,e12])
  change tb≤6*(sa 1).length+7*(sa 3).length+16 at bb
  change tb≤6*(store 1).length+7*(store 3).length+16 at bb
  change Executes (bitLookup 7 activeOldRoles) sa tb
    (Function.update sa 6 (RealizabilityVerifier.BitGraph.bitAt (sa 1) (sa 3).length::sa 6)) at rb
  have rbResult : Function.update sa 6 (RealizabilityVerifier.BitGraph.bitAt (sa 1) (sa 3).length::sa 6)=
      Function.update sa 6 [b]:=by simp [sa,b,e6]
  rw [rbResult] at rb
  let sb:=Function.update sa 6 [b]
  obtain ⟨tc,bc,rc⟩:=bitLookup_executes 7 activeOutsideRoles sb
    (by simp [sb,sa,activeOutsideRoles,e10]) (by simp [sb,sa,activeOutsideRoles,e11])
    (by simp [sb,sa,activeOutsideRoles,e12])
  change tc≤6*(sb 2).length+7*(sb 3).length+16 at bc
  have at2 : sb 2=store 2:=by simp [sb,sa]
  have at3 : sb 3=store 3:=by simp [sb,sa]
  rw [at2,at3] at bc
  change Executes (bitLookup 7 activeOutsideRoles) sb tc
    (Function.update sb 7 (RealizabilityVerifier.BitGraph.bitAt (sb 2) (sb 3).length::sb 7)) at rc
  have rcResult : Function.update sb 7 (RealizabilityVerifier.BitGraph.bitAt (sb 2) (sb 3).length::sb 7)=
      Function.update sb 7 [c]:=by simp [sb,sa,c,e7]
  rw [rcResult] at rc
  let sc:=Function.update sb 7 [c]
  have evaluate:=GraphExpr.compile_executes activeFlagRegisters 8
    (by intro i;fin_cases i <;> decide) GraphExpr.active ![a,b,c] sc (fun _=>[])
    (by intro i;fin_cases i <;> simp [activeFlagRegisters,sc,sb,sa])
  have outputAt : sc 8=store 8:=by simp [sc,sb,sa]
  rw [outputAt,GraphExpr.eval_active] at evaluate
  let calculated:=Function.update sc 8 ((a||b||c)::store 8)
  obtain ⟨cleanupTime,cleanupBound,cleanup⟩:=DagValidation.clear_selected_executes activeFlagCells calculated 1
    (by intro r member;simp only [activeFlagCells,List.mem_cons,List.not_mem_nil,or_false] at member
        rcases member with rfl|rfl|rfl <;> simp [calculated,sc,sb,sa])
  have final : clearedStore activeFlagCells calculated=Function.update store 8 ((a||b||c)::store 8):=by
    funext r
    fin_cases r <;> simp [clearedStore,activeFlagCells,calculated,sc,sb,sa,e5,e6,e7]
  rw [final] at cleanup
  let cleaned:=Function.update store 8 ((a||b||c)::store 8)
  have increment:=pushBit_executes (3:Fin 14) true cleaned
  have index : cleaned 3=store 3:=by simp [cleaned]
  rw [index] at increment
  change cleanupTime≤3*(1+2) at cleanupBound
  have execution:=ra.sequence (rb.sequence (rc.sequence (evaluate.sequence (cleanup.sequence increment))))
  change Executes activeItem store (ta+1+(tb+1+(tc+1+(22+1+(cleanupTime+1+1))))) _ at execution
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def activeValues (newBits oldBits outsideBits : List Bool) : Nat → Nat → List Bool
  | _,0=>[]
  | start,count+1=>activeBit newBits oldBits outsideBits start::
      activeValues newBits oldBits outsideBits (start+1) count
@[simp] theorem activeValues_length (newBits oldBits outsideBits : List Bool) (start count : Nat) :
    (activeValues newBits oldBits outsideBits start count).length=count:=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>simp [activeValues,ih]
def activeLoopStore (store : Store 12) (bits : List Bool) : Store 12:=
  Function.update (Function.update (Function.update store 13 [])
    8 ((activeValues (store 0) (store 1) (store 2) (store 3).length bits.length).reverse++store 8))
    3 (List.replicate bits.length true++store 3)
theorem activeLoop_executes (store : Store 12) (bits : List Bool) (counted : store 13=bits)
    (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) :
    ∃ time ≤ bits.length*(100*((store 0).length+(store 1).length+(store 2).length+
        (store 3).length+bits.length+1)+2)+1,
      Executes (forEach 13 activeItem) store time (activeLoopStore store bits):=by
  induction bits generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (13:Fin 14) activeItem store counted
    have final : activeLoopStore store []=store:=by
      funext r
      by_cases r14 : r=3 <;> by_cases r15 : r=13 <;> by_cases r16 : r=8 <;>
        simp [activeLoopStore,activeValues,r14,r15,r16,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 13 bits
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=activeItem_executes consumed
      (by simp [consumed,e5]) (by simp [consumed,e6]) (by simp [consumed,e7])
      (by simp [consumed,e10]) (by simp [consumed,e11]) (by simp [consumed,e12])
    let middle:=activeItemStore consumed
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,activeItemStore,consumed])
      (by simp [middle,activeItemStore,consumed,e5]) (by simp [middle,activeItemStore,consumed,e6])
      (by simp [middle,activeItemStore,consumed,e7]) (by simp [middle,activeItemStore,consumed,e10])
      (by simp [middle,activeItemStore,consumed,e11]) (by simp [middle,activeItemStore,consumed,e12])
    have firstRun:=repeat_iteration (13:Fin 14) activeItem store bit bits counted bodyTime finishBody bodyRun bodyHalted
    have final : activeLoopStore middle bits=activeLoopStore store (bit::bits):=by
      funext r
      by_cases r14 : r=3 <;> by_cases r15 : r=13 <;> by_cases r16 : r=8 <;>
        simp [activeLoopStore,middle,activeItemStore,consumed,activeValues,activeBit,
          r14,r15,r16,List.replicate_succ',List.append_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have tailSize : (middle 0).length+(middle 1).length+(middle 2).length+
          (middle 3).length+bits.length+1=
          (store 0).length+(store 1).length+(store 2).length+(store 3).length+(bit::bits).length+1:=by
        simp [middle,activeItemStore,consumed];omega
      rw [tailSize] at tailBound
      simp only [consumed,Function.update_of_ne (by decide : (0:Fin 14)≠13),
        Function.update_of_ne (by decide : (1:Fin 14)≠13),Function.update_of_ne (by decide : (2:Fin 14)≠13),
        Function.update_of_ne (by decide : (3:Fin 14)≠13)] at bodyBound
      let S:=(store 0).length+(store 1).length+(store 2).length+(store 3).length+(bit::bits).length+1
      have bodyLimit : bodyTime ≤ 100*S:=by
        apply bodyBound.trans
        exact Nat.mul_le_mul_left _ (by dsimp only [S];omega)
      change bodyTime+2+tailTime ≤ (bit::bits).length*(100*S+2)+1
      change tailTime ≤ bits.length*(100*S+2)+1 at tailBound
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
theorem activeValues_map (newBits oldBits outsideBits : List Bool) (start count : Nat) :
    activeValues newBits oldBits outsideBits start count=
      (List.range count).map (fun offset=>activeBit newBits oldBits outsideBits (start+offset)):=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    simp only [activeValues,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply congrArg (fun f=>(List.range count).map f)
    funext offset
    rw [show start+1+offset=start+(offset+1) by omega]
    rfl
theorem activeValues_fields (size : Nat) (newBits oldBits outsideBits degreeBits leavingBits
    deficitBits parentBits incomingBits : List Bool) :
    activeValues newBits oldBits outsideBits 0 size=
      RealizabilityVerifier.CompactGraph.vectorBits (RealizabilityVerifier.CompactGraph.fieldsActive
        (RealizabilityVerifier.CompactGraph.fieldsFromBits size newBits oldBits outsideBits
          degreeBits leavingBits deficitBits parentBits incomingBits)):=by
  rw [activeValues_map]
  apply List.ext_getElem
  · simp
  · intro i left right
    have inside : i<size:=by simpa using left
    simp only [List.getElem_map,List.getElem_range,Nat.zero_add,
      RealizabilityVerifier.CompactGraph.vectorBits,List.getElem_ofFn]
    rfl
def activeVector : Routine 12:=sequence (ofProgram (ListPrograms.copyProgram 11 4 13 10))
  (sequence (forEach 13 activeItem)
    (sequence (ofProgram (ListPrograms.reverseProgram 12 8 5)) (clear 3)))
theorem activeVector_executes (store : Store 12)
    (e3 : store 3=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[]) (e8 : store 8=[])
    (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[]) :
    ∃ time ≤ 1000*((store 0).length+(store 1).length+(store 2).length+(store 4).length+1)^2,
      Executes activeVector store time (Function.update store 5
        (activeValues (store 0) (store 1) (store 2) 0 (store 4).length)):=by
  have copying:=copy_executes 11 4 13 10 (by decide) (by decide) (by decide) store e10
  rw [e13,List.append_nil] at copying
  let prepared:=Function.update store 13 (store 4)
  obtain ⟨loopTime,loopBound,loopRun⟩:=activeLoop_executes prepared (store 4) (by simp [prepared])
    (by simp [prepared,e5]) (by simp [prepared,e6]) (by simp [prepared,e7])
    (by simp [prepared,e10]) (by simp [prepared,e11]) (by simp [prepared,e12])
  let scanned:=activeLoopStore prepared (store 4)
  have reversing:=reverse_executes 12 8 5 (by decide) scanned
  have outputAt : scanned 8=(activeValues (store 0) (store 1) (store 2) 0 (store 4).length).reverse:=by
    simp [scanned,activeLoopStore,prepared,e3,e8]
  have emptyAt : scanned 5=[]:=by simp [scanned,activeLoopStore,prepared,e5]
  rw [outputAt,emptyAt,List.append_nil,List.reverse_reverse,List.length_reverse,activeValues_length] at reversing
  let reversed:=Function.update (Function.update scanned 8 []) 5
    (activeValues (store 0) (store 1) (store 2) 0 (store 4).length)
  have cleaning:=clear_executes (3:Fin 14) reversed
  have indexAt : reversed 3=List.replicate (store 4).length true:=by
    simp [reversed,scanned,activeLoopStore,prepared,e3]
  rw [indexAt,List.length_replicate] at cleaning
  have final : Function.update reversed 3 []=Function.update store 5
      (activeValues (store 0) (store 1) (store 2) 0 (store 4).length):=by
    funext r
    fin_cases r <;> simp [reversed,scanned,activeLoopStore,prepared,e3,e8,e13]
  rw [final] at cleaning
  have loopLimit : loopTime≤(store 4).length*(100*((store 0).length+(store 1).length+
      (store 2).length+(store 4).length+1)+2)+1:=by simpa [prepared,e3] using loopBound
  let S:=(store 0).length+(store 1).length+(store 2).length+(store 4).length+1
  have width : (store 4).length≤ S:=by dsimp only [S];omega
  have loopLimit' : loopTime≤100*S^2+2*S+1:=by
    have bound : loopTime≤ S*(100*S+2)+1:=loopLimit.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ width) 1)
    have expansion (x : Nat) : x*(100*x+2)+1=100*x^2+2*x+1:=by ring
    exact expansion S ▸ bound
  have linear : S≤ S^2:=Nat.le_self_pow (by decide) _
  have positive : 1≤ S^2:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _≤1000*S^2;dsimp only [S] at loopLimit' linear positive ⊢;omega,
    copying.sequence (loopRun.sequence (reversing.sequence cleaning))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def initialNodeHeaderRoles : FullListWorkspace 9:=⟨![17,1,0,2,23,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def initialWeightHeaderRoles : FullListWorkspace 9:=⟨![20,1,0,2,25,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def initialPrefix : Routine 24:=sequence (readListHeader 9 initialNodeHeaderRoles)
  (sequence (readListHeader 9 initialWeightHeaderRoles)
    (sequence (clear 25) (sequence (forEach 23 initialItem) (clear 18))))
def initialPrefixStore (store : Store 24) (nodes : List Executable.Node) (values : List Nat)
    (leaders nonleaders : Nat) (nodeSuffix weightSuffix : List Bool) : Store 24:=
  Function.update (Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    21 (leaders+initialRangeSum nodes true 0 values).bits)
    22 (nonleaders+initialRangeSum nodes false 0 values).bits
theorem initialPrefix_executes (store : Store 24) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 26,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 17=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 20=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (leaders nonleaders : Nat) (first : store 21=leaders.bits) (second : store 22=nonleaders.bits) :
    ∃ time ≤ 13000*((store 17).length+(store 20).length+leaders.size+nonleaders.size+1)^5,
      Executes initialPrefix store time (initialPrefixStore store nodes values leaders nonleaders nodeSuffix weightSuffix):=by
  have nodePositive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have countPositive (value : Nat) : 0<(Encoding.natural.encode value).length:=by simp only [Encoding.natural_length];omega
  have nodeWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (initialNodeHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [initialNodeHeaderRoles,work,e23]
  obtain ⟨nodeTime,nodeBound,nodeRead⟩:=readListHeader_canonical 9 initialNodeHeaderRoles store accepted tail
    status nodeWork Encoding.node nodePositive nodes nodeSuffix nodeInput
  let nodeReady:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++nodeSuffix))
    23 (List.replicate nodes.length true)
  have weightWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      nodeReady (initialWeightHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodeReady,initialWeightHeaderRoles,work,e25]
  obtain ⟨weightTime,weightBound,weightRead⟩:=readListHeader_canonical 9 initialWeightHeaderRoles nodeReady accepted tail
    (by simp [initialWeightHeaderRoles,nodeReady,status]) weightWork Encoding.natural countPositive values weightSuffix
    (by simp [initialWeightHeaderRoles,nodeReady,weightInput])
  let bothReady:=Function.update (Function.update nodeReady 20 (Encoding.sequence Encoding.natural values++weightSuffix))
    25 (List.replicate values.length true)
  have clearing:=clear_executes (25:Fin 26) bothReady
  have countAt : bothReady 25=List.replicate values.length true:=by simp [bothReady]
  rw [countAt,List.length_replicate] at clearing
  let ready:=Function.update bothReady 25 []
  have readyWork (r : Fin 26) (small : r.val<17) (different : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro same;subst r;norm_num at small
    have n20 : r≠20:=by intro same;subst r;norm_num at small
    have n23 : r≠23:=by intro same;subst r;norm_num at small
    have n25 : r≠25:=by intro same;subst r;norm_num at small
    simp [ready,bothReady,nodeReady,n17,n20,n23,n25,work r small different]
  obtain ⟨loopTime,loopBound,loopRun⟩:=initialLoop_executes ready accepted tail
    (by simp [ready,bothReady,nodeReady,status]) readyWork
    (by simp [ready,bothReady,nodeReady,e19]) (by simp [ready,bothReady,nodeReady,e24]) (by simp [ready])
    nodes 0 values (by omega) nodeSuffix (by simp [ready,bothReady,nodeReady])
    (by simp [ready,bothReady,nodeReady,e18]) leaders nonleaders
    (by simp [ready,bothReady,nodeReady,first]) (by simp [ready,bothReady,nodeReady,second])
    weightSuffix (by simp [ready,bothReady]) (List.replicate nodes.length true)
    (by simp [ready,bothReady,nodeReady]) (by simp [length])
  let scanned:=initialLoopStore ready nodes 0 leaders nonleaders values weightSuffix
  have clearIndex:=clear_executes (18:Fin 26) scanned
  have indexAt : scanned 18=List.replicate values.length true:=by
    simp [scanned,initialLoopStore,ready,bothReady,nodeReady,e18]
  rw [indexAt,List.length_replicate] at clearIndex
  have final : Function.update scanned 18 []=initialPrefixStore store nodes values leaders nonleaders nodeSuffix weightSuffix:=by
    funext r
    fin_cases r <;> simp [scanned,initialLoopStore,ready,bothReady,nodeReady,initialPrefixStore,e18,e23,e25]
  rw [final] at clearIndex
  have nodeShorter : (ready 17).length≤(store 17).length:=by
    rw [nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  have weightShorter : (ready 20).length≤(store 20).length:=by
    rw [weightInput]
    change (Encoding.sequence Encoding.natural values++weightSuffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++weightSuffix).length
    simp only [List.length_append];omega
  have countBound : values.length≤(store 17).length:=by
    have count:=DagValidation.node_sequence_count_le nodes
    rw [nodeInput]
    change values.length≤((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  let S:=(store 17).length+(store 20).length+leaders.size+nonleaders.size+1
  have positive : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have readNode : nodeTime≤1820*S^3:=by apply nodeBound.trans;gcongr;change (store 17).length+1≤ S;dsimp only [S];omega
  have readWeight : weightTime≤1820*S^3:=by apply weightBound.trans;gcongr;change (store 20).length+1≤ S;dsimp only [S];omega
  have inputS : (ready 17).length+(ready 20).length+leaders.size+nonleaders.size+1≤ S:=by dsimp only [S];omega
  have loopLimit : loopTime≤8000*S^5+2*S+1:=by
    have bound : loopTime≤ S*(8000*S^4+2)+1:=loopBound.trans (by gcongr)
    nlinarith
  have cube : S^3≤ S^5:=Nat.pow_le_pow_right positive (by decide)
  have linear : S≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^5:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _≤13000*S^5;omega,
    nodeRead.sequence (weightRead.sequence (clearing.sequence (loopRun.sequence clearIndex)))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem initialRangeSum_size (nodes : List Executable.Node) (start : Nat) (values : List Nat)
    (leaders nonleaders : Nat) :
    (leaders+initialRangeSum nodes true start values).size+
      (nonleaders+initialRangeSum nodes false start values).size ≤
        leaders.size+nonleaders.size+(Encoding.sequence Encoding.natural values).length:=by
  induction values generalizing start leaders nonleaders with
  | nil=>simp [initialRangeSum,Encoding.sequence]
  | cons value values ih=>
    have next:=ih (start+1)
      (leaders+initialContribution (nodes[start]?.getD default) true value)
      (nonleaders+initialContribution (nodes[start]?.getD default) false value)
    have entry:=initial_totals_size (nodes[start]?.getD default) leaders nonleaders value
    simp only [initialRangeSum,Encoding.sequence,List.length_append,Encoding.natural_length]
    simp only [Nat.add_assoc] at next
    omega
def initialPrefixRoles : Fin 26 ↪ Fin 28 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 28=>r.val) same
def initialGuardRoles : Fin 10 ↪ Fin 28:=⟨![21,22,26,27,1,0,2,3,4,5],by decide⟩
def initialCheck : Routine 26:=sequence (mapRegisters initialPrefixRoles initialPrefix)
  (mapRegisters initialGuardRoles initialBoundsGuard)
def initialScanCheck (nodes : List Executable.Node) (values : List Nat) (ell order : Nat) : Bool:=
  initialBoundsCheck (initialRangeSum nodes true 0 values) (initialRangeSum nodes false 0 values) ell order
def initialCheckStore (store : Store 26) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (values : List Nat) (ell order : Nat)
    (nodeSuffix weightSuffix : List Bool) : Store 26:=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
      21 (initialRangeSum nodes true 0 values).bits) 22 (initialRangeSum nodes false 0 values).bits)
        1 ((accepted&&initialScanCheck nodes values ell order)::tail)
theorem initialCheck_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e21 : store 21=[]) (e22 : store 22=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 17=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 20=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (ell order : Nat) (leaderInput : store 26=ell.bits) (orderInput : store 27=order.bits) :
    ∃ time ≤ 13200*((store 17).length+(store 20).length+ell.size+order.size+1)^5,
      Executes initialCheck store time
        (initialCheckStore store accepted tail nodes values ell order nodeSuffix weightSuffix):=by
  let original : Store 24:=store ∘ initialPrefixRoles
  have originalWork (r : Fin 26) (small : r.val<17) (different : r≠1) : original r=[]:=by
    apply work (initialPrefixRoles r) small
    intro same
    exact different (initialPrefixRoles.injective (same.trans (show 1=initialPrefixRoles 1 from rfl)))
  obtain ⟨scanTime,scanBound,scanRun⟩:=initialPrefix_executes original accepted tail status originalWork
    e18 e19 e23 e24 e25 nodes values length nodeSuffix weightSuffix nodeInput weightInput
    0 0 e21 e22
  let scanned:=Function.update (Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
      21 (initialRangeSum nodes true 0 values).bits) 22 (initialRangeSum nodes false 0 values).bits
  have scanning : Executes (mapRegisters initialPrefixRoles initialPrefix) store scanTime scanned:=by
    apply relocate_executes_frame initialPrefix initialPrefixRoles store scanned original
      (initialPrefixStore original nodes values 0 0 nodeSuffix weightSuffix) scanTime rfl _ _ scanRun
    · intro r
      fin_cases r <;> simp [scanned,initialPrefixStore,original,initialPrefixRoles]
    · intro r outside
      have n17 : r≠17:=by intro same;subst r;exact outside 17 rfl
      have n20 : r≠20:=by intro same;subst r;exact outside 20 rfl
      have n21 : r≠21:=by intro same;subst r;exact outside 21 rfl
      have n22 : r≠22:=by intro same;subst r;exact outside 22 rfl
      simp [scanned,n17,n20,n21,n22]
  let guardInput : Store 8:=scanned ∘ initialGuardRoles
  have guardEmpty (r : Fin 10) (large : 5 ≤ r.val) : guardInput r=[]:=by
    fin_cases r
    all_goals try norm_num at large
    all_goals simp [guardInput,initialGuardRoles,scanned,work]
  obtain ⟨guardTime,guardBound,guardRun⟩:=initialBoundsGuard_executes guardInput
    (initialRangeSum nodes true 0 values) (initialRangeSum nodes false 0 values) ell order
    (by simp [guardInput,initialGuardRoles,scanned]) (by simp [guardInput,initialGuardRoles,scanned])
    (by simp [guardInput,initialGuardRoles,scanned,leaderInput])
    (by simp [guardInput,initialGuardRoles,scanned,orderInput]) accepted tail
    (by simp [guardInput,initialGuardRoles,scanned,status]) guardEmpty
  have checking : Executes (mapRegisters initialGuardRoles initialBoundsGuard) scanned guardTime
      (initialCheckStore store accepted tail nodes values ell order nodeSuffix weightSuffix):=by
    apply relocate_executes_frame initialBoundsGuard initialGuardRoles scanned _ guardInput
      (Function.update guardInput 4 ((accepted&&initialScanCheck nodes values ell order)::tail))
      guardTime rfl _ _ guardRun
    · intro r
      fin_cases r <;> simp [guardInput,initialGuardRoles,initialCheckStore,scanned]
    · intro r outside
      have n1 : r≠1:=by intro same;subst r;exact outside 4 rfl
      simp [initialCheckStore,scanned,n1]
  have countSize:=initialRangeSum_size nodes 0 values 0 0
  simp only [Nat.zero_add,Nat.size_zero,Nat.add_zero] at countSize
  have weightLength : (Encoding.sequence Encoding.natural values).length ≤ (store 20).length:=by
    rw [weightInput]
    change _ ≤ ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++weightSuffix).length
    simp only [List.length_append];omega
  let S:=(store 17).length+(store 20).length+ell.size+order.size+1
  change scanTime ≤ 13000*((store 17).length+(store 20).length+0+0+1)^5 at scanBound
  simp only [Nat.add_zero] at scanBound
  have scanLimit : scanTime ≤ 13000*S^5:=by
    apply scanBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 5)
  have guardLimit : guardTime ≤ 100*S:=by
    apply guardBound.trans
    exact Nat.mul_le_mul_left _ (by dsimp only [S];omega)
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 13200*S^5;omega,scanning.sequence checking⟩
theorem initialScanCheck_verifier_component (vista : Executable.Vista) (weights : Array Nat)
    (ell order : Nat) (length : weights.size=vista.nodes.size) :
    initialScanCheck vista.nodes.toList weights.toList ell order=
      decide (0<ell ∧ ell ≤ order ∧ RealizabilityVerifier.initialCount vista weights true ≤ ell ∧
        RealizabilityVerifier.initialCount vista weights false ≤ order-ell):=by
  simp only [initialScanCheck,initialBoundsCheck,initialRangeSum_vista vista weights true length,
    initialRangeSum_vista vista weights false length]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem canonical_mapping_set_bound (mapping : Array Nat) (index value bound : Nat)
    (old : ∀ i : Nat,mapping[i]?.getD 0 ≤ bound) (fresh : value ≤ bound) :
    ∀ i : Nat,(mapping.set! index value)[i]?.getD 0 ≤ bound := by
  intro i
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
  split
  · split <;> simp_all
  · exact old i
theorem canonical_reference_encoded_bound (mapping : Array Nat) (node : Node) (width : Nat)
    (bounded : ∀ i : Nat,mapping[i]?.getD 0 ≤ width) :
    (Encoding.node.encode (referenceMap mapping node)).length ≤
      (2*width+3)*((Encoding.node.encode node).length+1) := by
  have sizes : ∀ i : Nat,(mapping[i]?.getD 0).size ≤ width := fun i=>
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (bounded i)
  have mapped := referenceMap_encoded_length mapping node width sizes
  have entries := incoming_length_le_bits node.incoming
  have count : node.incoming.length ≤ (Encoding.node.encode node).length := by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    rw [Encoding.sequence_length] at entries
    simp only [Encoding.product,List.length_append,Encoding.natural_length] at entries
    omega
  have product := Nat.mul_le_mul_left (2*width) (Nat.add_le_add_right count 1)
  nlinarith only [mapped,product,Nat.zero_le (Encoding.node.encode node).length]
theorem canonical_intern_payload_bound (pool : Array Node) (node : Node) :
    (Encoding.sequence Encoding.node (intern pool node).1.toList).length ≤
      (Encoding.sequence Encoding.node pool.toList).length+(Encoding.node.encode node).length := by
  unfold intern
  split
  · exact Nat.le_add_right _ _
  · simp only [Array.toList_push,Encoding.sequence_length,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,le_refl]
theorem canonicalInsertFold_bounds (source : Vista) (indices : List Nat) (state : CanonicalState)
    (width length : Nat) (capacity : state.1.size+indices.length ≤ width)
    (bounded : ∀ i : Nat,state.2[i]?.getD 0 ≤ width)
    (nodes : ∀ i∈indices,(Encoding.node.encode (source.node i)).length ≤ length) :
    let next := indices.foldl (canonicalInsert source) state
    next.1.size ≤ state.1.size+indices.length ∧
    next.2.size=state.2.size ∧
    (∀ i : Nat,next.2[i]?.getD 0 ≤ width) ∧
    (Encoding.sequence Encoding.node next.1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+indices.length*((2*width+3)*(length+1)) := by
  induction indices generalizing state with
  | nil =>
    exact ⟨by simp,rfl,bounded,by simp⟩
  | cons index indices ih =>
    let node := referenceMap state.2 (source.node index)
    let current := canonicalInsert source state index
    have size : current.1.size ≤ state.1.size+1 := intern_size_le_succ state.1 node
    have nextCapacity : current.1.size+indices.length ≤ width := by
      simp only [List.length_cons] at capacity
      omega
    have refInside : (intern state.1 node).2 < (intern state.1 node).1.size := intern_index_lt _ _
    have bound : ∀ i : Nat,current.2[i]?.getD 0 ≤ width := by
      apply canonical_mapping_set_bound _ _ _ _ bounded
      change (intern state.1 node).2 ≤ width
      change (intern state.1 node).1.size ≤ state.1.size+1 at size
      simp only [List.length_cons] at capacity
      omega
    obtain ⟨more,mapSize,finalBound,payload⟩ := ih current nextCapacity bound
      (fun i member=>nodes i (by simp [member]))
    have mapped := (canonical_reference_encoded_bound state.2 (source.node index) width bounded).trans
      (Nat.mul_le_mul_left (2*width+3) (Nat.add_le_add_right (nodes index (by simp)) 1))
    have emitted := canonical_intern_payload_bound state.1 node
    dsimp only [node] at emitted
    have currentSize : current.2.size=state.2.size := by simp [current,canonicalInsert]
    simp only [List.foldl_cons,List.length_cons]
    refine ⟨?_,mapSize.trans currentSize,finalBound,?_⟩
    · exact more.trans (by simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        Nat.add_le_add_right size indices.length)
    change (Encoding.sequence Encoding.node (indices.foldl (canonicalInsert source) current).1.toList).length ≤ _
    change (Encoding.sequence Encoding.node (intern state.1 (referenceMap state.2 (source.node index))).1.toList).length+
      indices.length*((2*width+3)*(length+1)) ≥
      (Encoding.sequence Encoding.node (indices.foldl (canonicalInsert source) current).1.toList).length at payload
    nlinarith only [payload,mapped,emitted]
theorem canonicalLevel_bounds (source : Vista) (state : CanonicalState) (level width length : Nat)
    (capacity : state.1.size+source.nodes.size ≤ width)
    (bounded : ∀ i : Nat,state.2[i]?.getD 0 ≤ width)
    (nodes : ∀ i, i < source.nodes.size → (Encoding.node.encode (source.node i)).length ≤ length) :
    let next := canonicalLevel source state level
    next.1.size ≤ state.1.size+source.nodes.size ∧
    next.2.size=state.2.size ∧
    (∀ i : Nat,next.2[i]?.getD 0 ≤ width) ∧
    (Encoding.sequence Encoding.node next.1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+source.nodes.size*((2*width+3)*(length+1)) := by
  let order := (levelNodes source level).mergeSort (fun i j=>
    lexLE (referenceMap state.2 (source.node i)).key (referenceMap state.2 (source.node j)).key)
  have count : order.length ≤ source.nodes.size := by
    simp only [order,List.length_mergeSort,levelNodes]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have inside : ∀ i∈order,i < source.nodes.size := by
    intro i member
    simp only [order,List.mem_mergeSort,levelNodes,List.mem_filter,List.mem_range] at member
    exact member.1
  obtain ⟨size,mapSize,mapping,payload⟩ := canonicalInsertFold_bounds source order state width length
    (by omega) bounded (fun i member=>nodes i (inside i member))
  refine ⟨size.trans (Nat.add_le_add_left count _),mapSize,mapping,?_⟩
  exact payload.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
def canonicalPrefix (source : Vista) (levels : Nat) : CanonicalState :=
  (List.range levels).foldl (canonicalLevel source) (#[],Array.replicate source.nodes.size 0)
theorem canonicalPrefix_bounds (source : Vista) (levels length : Nat) (steps : levels ≤ source.nodes.size)
    (nodes : ∀ i, i < source.nodes.size → (Encoding.node.encode (source.node i)).length ≤ length) :
    (canonicalPrefix source levels).1.size ≤ levels*source.nodes.size ∧
    (canonicalPrefix source levels).2.size=source.nodes.size ∧
    (∀ i : Nat,(canonicalPrefix source levels).2[i]?.getD 0 ≤ source.nodes.size^2) ∧
    (Encoding.sequence Encoding.node (canonicalPrefix source levels).1.toList).length ≤
      levels*source.nodes.size*((2*source.nodes.size^2+3)*(length+1)) := by
  induction levels with
  | zero =>
    simp only [canonicalPrefix,List.range_zero,List.foldl_nil,Array.size_empty,Array.size_replicate,
      Nat.zero_mul,Array.toList_empty,Encoding.sequence,List.length_nil,Nat.le_refl,true_and]
    refine ⟨?_,trivial⟩
    intro i
    simp only [Array.getElem?_replicate]
    split <;> simp
  | succ levels ih =>
    obtain ⟨count,mapSize,bounded,payload⟩ := ih (by omega)
    have capacity : (canonicalPrefix source levels).1.size+source.nodes.size ≤ source.nodes.size^2 := by
      nlinarith only [count,steps]
    obtain ⟨countNext,mapSizeNext,boundedNext,payloadNext⟩ :=
      canonicalLevel_bounds source (canonicalPrefix source levels) levels (source.nodes.size^2) length capacity bounded nodes
    have next : canonicalPrefix source (levels+1)=canonicalLevel source (canonicalPrefix source levels) levels := by
      simp [canonicalPrefix,List.range_succ]
    rw [next]
    refine ⟨by nlinarith only [countNext,count],mapSizeNext.trans mapSize,boundedNext,?_⟩
    nlinarith only [payloadNext,payload]
end Counting.Executable
end


