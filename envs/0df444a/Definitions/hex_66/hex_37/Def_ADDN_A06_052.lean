-- Prove2me | Definitions.hex_66.hex_37.Def_ADDN_A06_052
-- name    : ADDN_A06_052
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:06:12.186968+00:00
-- url     : https://prove2.me/theorems/6637e22b-18a3-557a-9873-9a6bb1c5c06a
-- title:
--   ADDN library part A06_052
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityArcMatrix`, `Counting.StackRealizabilityGraphTables`, `Counting.StackRealizabilityReachTarget`, `Counting.StackRealizabilityReachTargets`, `Counting.StackRealizabilityReachPass`, `Counting.StackRealizabilityReachStep`, `Counting.StackRealizabilityReachIteration`, `Counting.StackRealizabilityReachInitialLoop`, `Counting.StackRealizabilityReachInitial`, `Counting.StackRealizabilityReachSource`, `Counting.StackRealizabilityReachImplication`, `Counting.StackRealizabilityReachActive`, `Counting.StackRealizabilityReachRowPrepare`, `Counting.StackRealizabilityReachRow`, `Counting.StackRealizabilityReachRows`, `Counting.StackRealizabilityReachCheck`, `Counting.StackRealizabilityGraphFile`, `Counting.StackRealizabilityGraphCheck`, `Counting.StackRealizabilityGraphCheckSpec` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A05_026`, `Definitions.Def_ADDN_A05_044`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_4f.hex_b1.Def_ADDN_A05_026
import Definitions.hex_f9.hex_7c.Def_ADDN_A05_044

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def arcMatrix : Routine 30:=sequence (ofProgram (ListPrograms.copyProgram 29 29 31 26))
  (sequence (forEach 31 arcRow)
    (sequence (ofProgram (ListPrograms.reverseProgram 30 24 30))
      (sequence (clear 8) (clear 10))))
def ArcWorkspaceEmpty (store : Store 30) : Prop:=
  ∀r : Fin 32,8≤ r.val → r≠25 → r≠29 → store r=[]
theorem arcMatrix_executes (store : Store 30) (empty : ArcWorkspaceEmpty store) :
    ∃ time ≤ 1000000*(arcReadSize store+(store 29).length)^7,
      Executes arcMatrix store time (Function.update store 30
        (arcTableValues (arcTables store) (store 29).length 0 0 (store 29).length)):=by
  unfold ArcWorkspaceEmpty at empty
  have e8 : store 8=[]:=empty 8 (by decide) (by decide) (by decide)
  have e10 : store 10=[]:=empty 10 (by decide) (by decide) (by decide)
  have e24 : store 24=[]:=empty 24 (by decide) (by decide) (by decide)
  have e31 : store 31=[]:=empty 31 (by decide) (by decide) (by decide)
  have copyWidth:=copy_executes 29 29 31 26 (by decide) (by decide) (by decide) store
    (empty 26 (by decide) (by decide) (by decide))
  rw [e31,List.append_nil] at copyWidth
  let prepared:=Function.update store 31 (store 29)
  have work (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : prepared r=[]:=by
    have n25 : r≠25:=by intro same;subst r;simp at hi
    have n29 : r≠29:=by intro same;subst r;simp at hi
    have n31 : r≠31:=by intro same;subst r;simp at hi
    simp [prepared,n31,empty r (by omega) n25 n29]
  obtain ⟨loopTime,loopBound,loopRun⟩:=arcRows_executes prepared (store 29) (by simp [prepared]) work
    (by simp [prepared,empty]) (by simp [prepared,empty]) (by simp [prepared,empty])
    (by simp [prepared,empty]) (by simp [prepared,empty]) (by simp [prepared,empty])
  let scanned:=arcRowsStore prepared (store 29)
  have reverseOutput:=reverse_executes 30 24 30 (by decide) scanned
  have matrixAt : scanned 24=(arcTableValues (arcTables store) (store 29).length 0 0 (store 29).length).reverse:=by
    simp [scanned,arcRowsStore,prepared,e8,e10,e24]
  have outputEmpty : scanned 30=[]:=by simp [scanned,arcRowsStore,prepared,empty]
  rw [matrixAt,outputEmpty,List.append_nil,List.reverse_reverse,List.length_reverse,arcTableValues_length] at reverseOutput
  let reversed:=Function.update (Function.update scanned 24 []) 30
    (arcTableValues (arcTables store) (store 29).length 0 0 (store 29).length)
  have clearX:=clear_executes (8:Fin 32) reversed
  have xAt : reversed 8=List.replicate (store 29).length true:=by simp [reversed,scanned,arcRowsStore,prepared,e8]
  rw [xAt,List.length_replicate] at clearX
  let clearedX:=Function.update reversed 8 []
  have clearXY:=clear_executes (10:Fin 32) clearedX
  have xyAt : clearedX 10=(List.replicate (store 29).length (List.replicate (store 29).length true)).flatten:=by
    simp [clearedX,reversed,scanned,arcRowsStore,prepared,e10]
  rw [xyAt,List.length_flatten,List.map_replicate,List.length_replicate,List.sum_replicate,smul_eq_mul] at clearXY
  have final : Function.update clearedX 10 []=Function.update store 30
      (arcTableValues (arcTables store) (store 29).length 0 0 (store 29).length):=by
    funext r
    fin_cases r <;> simp [clearedX,reversed,scanned,arcRowsStore,prepared,empty]
  rw [final] at clearXY
  have preSize : arcReadSize prepared=arcReadSize store:=by simp [arcReadSize,prepared]
  have preWidth : prepared 29=store 29:=by simp [prepared]
  rw [preSize,preWidth] at loopBound
  let S:=arcReadSize store+(store 29).length
  have positive : 1≤ S:=by dsimp only [S,arcReadSize];omega
  have width : (store 29).length≤ S:=by dsimp only [S];omega
  have base : S+(store 29).length*((store 29).length+1)≤3*S^2:=by
    have product:=Nat.mul_le_mul width (show (store 29).length+1≤2*S by omega)
    have linear : S≤ S^2:=Nat.le_self_pow (by decide) _
    nlinarith only [product,linear]
  have loopLimit : loopTime≤270000*S^7+2*S+1:=by
    have bound : loopTime≤ S*(10000*(3*S^2)^3+2)+1:=loopBound.trans
      (Nat.add_le_add_right (Nat.mul_le_mul width (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 3)) 2)) 1)
    have expansion (x : Nat) : x*(10000*(3*x^2)^3+2)+1=270000*x^7+2*x+1:=by ring
    exact expansion S ▸ bound
  have square : (store 29).length*(store 29).length≤ S^7:=by
    calc
      _≤ S*S:=Nat.mul_le_mul width width
      _=S^2:=(pow_two S).symm
      _≤ S^7:=Nat.pow_le_pow_right positive (by decide)
  have linear : S≤ S^7:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^7:=Nat.one_le_pow _ _ positive
  have execution:=copyWidth.sequence (loopRun.sequence (reverseOutput.sequence (clearX.sequence clearXY)))
  exact ⟨_,by change _≤1000000*S^7;dsimp only [S] at loopLimit square linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier.CompactGraph
theorem arcMatrix_fields_executes (store : Store 30) (empty : ArcWorkspaceEmpty store) :
    ∃ time ≤ 1000000*(arcReadSize store+(store 29).length)^7,
      Executes arcMatrix store time (Function.update store 30
        (matrixBits (fieldsArc (fieldsFromBits (store 29).length (store 0) (store 1) (store 2)
          (store 3) (store 4) (store 5) (store 6) (store 7))))):=by
  obtain ⟨time,bound,run⟩:=arcMatrix_executes store empty
  rw [arcTableValues_fields] at run
  exact ⟨time,bound,run⟩
theorem activeVector_fields_executes (store : Store 12)
    (e3 : store 3=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[]) (e8 : store 8=[])
    (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[]) :
    ∃ time ≤ 1000*((store 0).length+(store 1).length+(store 2).length+(store 4).length+1)^2,
      Executes activeVector store time (Function.update store 5
        (vectorBits (fieldsActive (fieldsFromBits (store 4).length (store 0) (store 1) (store 2)
          [] [] [] [] [])))):=by
  obtain ⟨time,bound,run⟩:=activeVector_executes store e3 e5 e6 e7 e8 e10 e11 e12 e13
  rw [activeValues_fields (store 4).length (store 0) (store 1) (store 2) [] [] [] [] []] at run
  exact ⟨time,bound,run⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {registers : Nat}
def moveFlag (source target : Fin (registers+2)) : Routine registers:=
  branchRoutine source (pushBit target true) (pushBit target false)
theorem moveFlag_executes (source target : Fin (registers+2)) (different : source≠target)
    (store : Store registers) (bit : Bool) (tail : List Bool) (contents : store source=bit::tail) :
    Executes (moveFlag source target) store 2
      (Function.update (Function.update store source tail) target (bit::store target)):=by
  have push:=pushBit_executes target bit (Function.update store source tail)
  rw [Function.update_of_ne different.symm] at push
  cases bit
  · exact branch_executes_false source _ _ store _ tail 1 contents push
  · exact branch_executes_true source _ _ store _ tail 1 contents push
def reachTargetSeenRoles : Fin 7 ↪ Fin 17:=⟨![1,14,5,8,9,10,11],by decide⟩
def reachTarget : Routine 15:=sequence (ofProgram (ListPrograms.copyProgram 14 14 4 12))
  (sequence (ofProgram (ListPrograms.copyProgram 14 2 13 12))
    (sequence (bitLookup 10 reachTargetSeenRoles)
      (sequence reachLoop17 (sequence (moveFlag 5 16)
        (sequence (clear 3) (sequence (clear 4) (pushBit 14 true)))))))
def reachTargetValue (store : Store 15) : Bool:=
  reachFold (store 0) (store 1) (store 2).length 0 (store 14).length (store 2).length
    (RealizabilityVerifier.BitGraph.bitAt (store 1) (store 14).length)
def reachTargetStore (store : Store 15) : Store 15:=
  Function.update (Function.update store 16 (reachTargetValue store::store 16)) 14 (true::store 14)
theorem reachTarget_executes (store : Store 15)
    (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[]) :
    ∃ time ≤ 1000*((store 0).length+(store 1).length+(store 2).length+(store 14).length+1)^3,
      Executes reachTarget store time (reachTargetStore store):=by
  have first:=copy_executes 14 14 4 12 (by decide) (by decide) (by decide) store e12
  rw [e4,List.append_nil] at first
  let withIndex:=Function.update store 4 (store 14)
  have second:=copy_executes 14 2 13 12 (by decide) (by decide) (by decide) withIndex
    (by simp [withIndex,e12])
  have widthAt : withIndex 2=store 2:=by simp [withIndex]
  have counterAt : withIndex 13=[]:=by simp [withIndex,e13]
  rw [widthAt,counterAt,List.append_nil] at second
  let prepared:=Function.update withIndex 13 (store 2)
  let initial:=RealizabilityVerifier.BitGraph.bitAt (store 1) (store 14).length
  obtain ⟨readTime,readBound,reading⟩:=bitLookup_executes 10 reachTargetSeenRoles prepared
    (by simp [prepared,withIndex,reachTargetSeenRoles,e9])
    (by simp [prepared,withIndex,reachTargetSeenRoles,e10])
    (by simp [prepared,withIndex,reachTargetSeenRoles,e11])
  change readTime ≤ 6*(prepared 1).length+7*(prepared 14).length+16 at readBound
  have seenAt : prepared 1=store 1:=by simp [prepared,withIndex]
  have targetAt : prepared 14=store 14:=by simp [prepared,withIndex]
  rw [seenAt,targetAt] at readBound
  change Executes (bitLookup 10 reachTargetSeenRoles) prepared readTime
    (Function.update prepared 5 (RealizabilityVerifier.BitGraph.bitAt (prepared 1) (prepared 14).length::prepared 5)) at reading
  have initialStore : Function.update prepared 5
      (RealizabilityVerifier.BitGraph.bitAt (prepared 1) (prepared 14).length::prepared 5)=
        Function.update prepared 5 [initial]:=by simp [prepared,withIndex,initial,e5]
  rw [initialStore] at reading
  let read:=Function.update prepared 5 [initial]
  obtain ⟨loopTime,loopBound,loopRun⟩:=reachLoop17_executes read initial [] (store 2)
    (by simp [read]) (by simp [read,prepared])
    (by simp [read,prepared,withIndex,e6]) (by simp [read,prepared,withIndex,e7])
    (by simp [read,prepared,withIndex,e9]) (by simp [read,prepared,withIndex,e10])
    (by simp [read,prepared,withIndex,e11]) (by simp [read,prepared,withIndex,e12])
  let scanned:=reachLoop17Store read initial [] (store 2)
  have valueAt : scanned 5=[reachTargetValue store]:=by
    simp [scanned,reachLoop17Store,read,prepared,withIndex,reachTargetValue,initial,e3]
  have moving:=moveFlag_executes (5:Fin 17) 16 (by decide) scanned (reachTargetValue store) [] valueAt
  let emitted:=Function.update (Function.update scanned 5 []) 16 (reachTargetValue store::scanned 16)
  have clearSource:=clear_executes (3:Fin 17) emitted
  have sourceAt : emitted 3=List.replicate (store 2).length true:=by
    simp [emitted,scanned,reachLoop17Store,read,prepared,withIndex,e3]
  rw [sourceAt,List.length_replicate] at clearSource
  let noSource:=Function.update emitted 3 []
  have clearArc:=clear_executes (4:Fin 17) noSource
  have arcLength : (noSource 4).length=(store 2).length*(store 2).length+(store 14).length:=by
    simp [noSource,emitted,scanned,reachLoop17Store,read,prepared,withIndex]
  rw [arcLength] at clearArc
  let cleaned:=Function.update noSource 4 []
  have increment:=pushBit_executes (14:Fin 17) true cleaned
  have oldTarget : cleaned 14=store 14:=by
    simp [cleaned,noSource,emitted,scanned,reachLoop17Store,read,prepared,withIndex]
  rw [oldTarget] at increment
  have final : Function.update cleaned 14 (true::store 14)=reachTargetStore store:=by
    funext r
    fin_cases r <;> simp [cleaned,noSource,emitted,scanned,reachLoop17Store,read,prepared,withIndex,
      reachTargetStore,e3,e4,e5,e13]
  rw [final] at increment
  let S:=(store 0).length+(store 1).length+(store 2).length+(store 14).length+1
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have width : (store 2).length ≤ S:=by dsimp only [S];omega
  have square : (store 2).length*((store 2).length+1) ≤ 2*S^2:=by
    have product:=Nat.mul_le_mul width (show (store 2).length+1 ≤ 2*S by omega)
    have same : S*(2*S)=2*S^2:=by ring
    omega
  have linearSquare : S ≤ S^2:=Nat.le_self_pow (by decide) _
  have loopSize : (read 0).length+(read 1).length+(read 2).length+(read 3).length+(read 4).length+1+
      (store 2).length*((read 2).length+1) ≤ 3*S^2:=by
    simp only [read,prepared,withIndex,Function.update_of_ne (by decide : (0:Fin 17)≠5),
      Function.update_of_ne (by decide : (0:Fin 17)≠13),Function.update_of_ne (by decide : (0:Fin 17)≠4),
      Function.update_of_ne (by decide : (1:Fin 17)≠5),Function.update_of_ne (by decide : (1:Fin 17)≠13),
      Function.update_of_ne (by decide : (1:Fin 17)≠4),Function.update_of_ne (by decide : (2:Fin 17)≠5),
      Function.update_of_ne (by decide : (2:Fin 17)≠13),Function.update_of_ne (by decide : (2:Fin 17)≠4),
      Function.update_of_ne (by decide : (3:Fin 17)≠5),Function.update_of_ne (by decide : (3:Fin 17)≠13),
      Function.update_of_ne (by decide : (3:Fin 17)≠4),Function.update_of_ne (by decide : (4:Fin 17)≠5),
      Function.update_of_ne (by decide : (4:Fin 17)≠13),Function.update_self,e3,List.length_nil,Nat.add_zero]
    change S+(store 2).length*((store 2).length+1) ≤ _
    omega
  have loopLimit : loopTime ≤ 180*S^3+2*S+1:=by
    have bound : loopTime ≤ S*(60*(3*S^2)+2)+1:=by
      apply loopBound.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul width (Nat.add_le_add_right (Nat.mul_le_mul_left _ loopSize) 2)) 1
    have expansion (x : Nat) : x*(60*(3*x^2)+2)+1=180*x^3+2*x+1:=by ring
    exact expansion S ▸ bound
  have squareCube : S^2 ≤ S^3:=Nat.pow_le_pow_right positive (by decide)
  have linearCube : S ≤ S^3:=Nat.le_self_pow (by decide) _
  have oneCube : 1 ≤ S^3:=Nat.one_le_pow _ _ positive
  have widthSquare : (store 2).length*(store 2).length ≤ S^2:=by simpa only [pow_two] using Nat.mul_le_mul width width
  exact ⟨_,by change _ ≤ 1000*S^3;dsimp only [S] at loopLimit squareCube linearCube oneCube widthSquare ⊢;omega,
    first.sequence (second.sequence (reading.sequence (loopRun.sequence
      (moving.sequence (clearSource.sequence (clearArc.sequence increment))))))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def reachValues (arcs seen : List Bool) (width : Nat) : Nat → Nat → List Bool
  | _,0=>[]
  | start,count+1=>reachFold arcs seen width 0 start width
      (RealizabilityVerifier.BitGraph.bitAt seen start)::reachValues arcs seen width (start+1) count
@[simp] theorem reachValues_length (arcs seen : List Bool) (width start count : Nat) :
    (reachValues arcs seen width start count).length=count:=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>simp [reachValues,ih]
def reachTargetsStore (store : Store 15) (bits : List Bool) : Store 15:=
  Function.update (Function.update (Function.update store 15 [])
    16 ((reachValues (store 0) (store 1) (store 2).length (store 14).length bits.length).reverse++store 16))
    14 (List.replicate bits.length true++store 14)
theorem reachTargets_executes (store : Store 15) (bits : List Bool) (counted : store 15=bits)
    (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[]) :
    ∃ time ≤ bits.length*(1000*((store 0).length+(store 1).length+(store 2).length+
        (store 14).length+bits.length+1)^3+2)+1,
      Executes (forEach 15 reachTarget) store time (reachTargetsStore store bits):=by
  induction bits generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (15:Fin 17) reachTarget store counted
    have final : reachTargetsStore store []=store:=by
      funext r
      by_cases r14 : r=14 <;> by_cases r15 : r=15 <;> by_cases r16 : r=16 <;>
        simp [reachTargetsStore,reachValues,r14,r15,r16,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 15 bits
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=reachTarget_executes consumed
      (by simp [consumed,e3]) (by simp [consumed,e4]) (by simp [consumed,e5])
      (by simp [consumed,e6]) (by simp [consumed,e7]) (by simp [consumed,e9])
      (by simp [consumed,e10]) (by simp [consumed,e11]) (by simp [consumed,e12]) (by simp [consumed,e13])
    let middle:=reachTargetStore consumed
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,reachTargetStore,consumed])
      (by simp [middle,reachTargetStore,consumed,e3]) (by simp [middle,reachTargetStore,consumed,e4])
      (by simp [middle,reachTargetStore,consumed,e5]) (by simp [middle,reachTargetStore,consumed,e6])
      (by simp [middle,reachTargetStore,consumed,e7]) (by simp [middle,reachTargetStore,consumed,e9])
      (by simp [middle,reachTargetStore,consumed,e10]) (by simp [middle,reachTargetStore,consumed,e11])
      (by simp [middle,reachTargetStore,consumed,e12]) (by simp [middle,reachTargetStore,consumed,e13])
    have firstRun:=repeat_iteration (15:Fin 17) reachTarget store bit bits counted bodyTime finishBody bodyRun bodyHalted
    have final : reachTargetsStore middle bits=reachTargetsStore store (bit::bits):=by
      funext r
      by_cases r14 : r=14 <;> by_cases r15 : r=15 <;> by_cases r16 : r=16 <;>
        simp [reachTargetsStore,middle,reachTargetStore,consumed,reachValues,reachTargetValue,
          r14,r15,r16,List.replicate_succ',List.append_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have tailSize : (middle 0).length+(middle 1).length+(middle 2).length+
          (middle 14).length+bits.length+1=
          (store 0).length+(store 1).length+(store 2).length+(store 14).length+(bit::bits).length+1:=by
        simp [middle,reachTargetStore,consumed];omega
      rw [tailSize] at tailBound
      simp only [consumed,Function.update_of_ne (by decide : (0:Fin 17)≠15),
        Function.update_of_ne (by decide : (1:Fin 17)≠15),Function.update_of_ne (by decide : (2:Fin 17)≠15),
        Function.update_of_ne (by decide : (14:Fin 17)≠15)] at bodyBound
      let S:=(store 0).length+(store 1).length+(store 2).length+(store 14).length+(bit::bits).length+1
      have bodyLimit : bodyTime ≤ 1000*S^3:=by
        apply bodyBound.trans
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
      change bodyTime+2+tailTime ≤ (bit::bits).length*(1000*S^3+2)+1
      change tailTime ≤ bits.length*(1000*S^3+2)+1 at tailBound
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
set_option maxHeartbeats 1000000
theorem reachValues_map (arcs seen : List Bool) (width start count : Nat) :
    reachValues arcs seen width start count=(List.range count).map (fun offset=>
      reachFold arcs seen width 0 (start+offset) width (RealizabilityVerifier.BitGraph.bitAt seen (start+offset))):=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    simp only [reachValues,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply congrArg (fun f=>(List.range count).map f)
    funext offset
    rw [show start+1+offset=start+(offset+1) by omega]
    rfl
theorem reachValues_pass (size : Nat) (arcs seen : List Bool) :
    reachValues arcs seen size 0 size=RealizabilityVerifier.BitGraph.reachPass size arcs seen:=by
  rw [reachValues_map]
  apply List.ext_getElem
  · simp
  · intro i left right
    have inside : i<size:=by simpa using left
    simp only [List.getElem_map,List.getElem_range,Nat.zero_add]
    have same:=reachFold_target size arcs seen ⟨i,inside⟩
    simpa only [RealizabilityVerifier.BitGraph.bitAt,List.getElem?_eq_getElem right,Option.getD_some] using same
def reachPassRoutine : Routine 15:=sequence (ofProgram (ListPrograms.copyProgram 14 2 15 12))
  (sequence (forEach 15 reachTarget)
    (sequence (ofProgram (ListPrograms.reverseProgram 15 16 3)) (clear 14)))
theorem reachPass_executes (store : Store 15)
    (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[])
    (e14 : store 14=[]) (e15 : store 15=[]) (e16 : store 16=[]) :
    ∃ time ≤ 10000*((store 0).length+(store 1).length+(store 2).length+1)^4,
      Executes reachPassRoutine store time (Function.update store 3
        (RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1))):=by
  have copying:=copy_executes 14 2 15 12 (by decide) (by decide) (by decide) store e12
  rw [e15,List.append_nil] at copying
  let prepared:=Function.update store 15 (store 2)
  obtain ⟨loopTime,loopBound,loopRun⟩:=reachTargets_executes prepared (store 2)
    (by simp [prepared])
    (by simp [prepared,e3]) (by simp [prepared,e4]) (by simp [prepared,e5])
    (by simp [prepared,e6]) (by simp [prepared,e7]) (by simp [prepared,e9])
    (by simp [prepared,e10]) (by simp [prepared,e11]) (by simp [prepared,e12]) (by simp [prepared,e13])
  let scanned:=reachTargetsStore prepared (store 2)
  have reversing:=reverse_executes 15 16 3 (by decide) scanned
  have outputAt : scanned 16=(RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1)).reverse:=by
    simp [scanned,reachTargetsStore,prepared,e14,e16,reachValues_pass]
  have emptyAt : scanned 3=[]:=by simp [scanned,reachTargetsStore,prepared,e3]
  rw [outputAt,emptyAt,List.append_nil,List.reverse_reverse,List.length_reverse,
    RealizabilityVerifier.BitGraph.reachPass_length] at reversing
  let reversed:=Function.update (Function.update scanned 16 []) 3
    (RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1))
  have cleaning:=clear_executes (14:Fin 17) reversed
  have targetAt : reversed 14=List.replicate (store 2).length true:=by
    simp [reversed,scanned,reachTargetsStore,prepared,e14]
  rw [targetAt,List.length_replicate] at cleaning
  have final : Function.update reversed 14 []=Function.update store 3
      (RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1)):=by
    funext r
    fin_cases r <;> simp [reversed,scanned,reachTargetsStore,prepared,e14,e15,e16]
  rw [final] at cleaning
  have loopLimit : loopTime ≤ (store 2).length*(1000*
      ((store 0).length+(store 1).length+2*(store 2).length+1)^3+2)+1:=by
    simpa [prepared,e14,Nat.mul_two,Nat.two_mul,Nat.add_assoc] using loopBound
  let S:=(store 0).length+(store 1).length+(store 2).length+1
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have width : (store 2).length ≤ S:=by dsimp only [S];omega
  have base : (store 0).length+(store 1).length+2*(store 2).length+1 ≤ 2*S:=by dsimp only [S];omega
  have loopLimit' : loopTime ≤ 8000*S^4+2*S+1:=by
    have b : loopTime ≤ S*(1000*(2*S)^3+2)+1:=by
      apply loopLimit.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul width
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 3)) 2)) 1
    have expansion (x : Nat) : x*(1000*(2*x)^3+2)+1=8000*x^4+2*x+1:=by ring
    exact expansion S ▸ b
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _ ≤ 10000*S^4;dsimp only [S] at loopLimit' linear one ⊢;omega,
    copying.sequence (loopRun.sequence (reversing.sequence cleaning))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def reachStepRoutine : Routine 15:=sequence reachPassRoutine
  (sequence (clear 1) (sequence (ofProgram (ListPrograms.reverseProgram 15 3 4))
    (ofProgram (ListPrograms.reverseProgram 15 4 1))))
theorem reachStep_executes (store : Store 15)
    (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[])
    (e14 : store 14=[]) (e15 : store 15=[]) (e16 : store 16=[]) :
    ∃ time ≤ 11000*((store 0).length+(store 1).length+(store 2).length+1)^4,
      Executes reachStepRoutine store time (Function.update store 1
        (RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1))):=by
  obtain ⟨time,bound,passing⟩:=reachPass_executes store e3 e4 e5 e6 e7 e9 e10 e11 e12 e13 e14 e15 e16
  let bits:=RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1)
  let passed:=Function.update store 3 bits
  have clearing:=clear_executes (1:Fin 17) passed
  have oldAt : passed 1=store 1:=by simp [passed]
  rw [oldAt] at clearing
  let cleared:=Function.update passed 1 []
  have first:=reverse_executes 15 3 4 (by decide) cleared
  have bitsAt : cleared 3=bits:=by simp [cleared,passed]
  have emptyAt : cleared 4=[]:=by simp [cleared,passed,e4]
  rw [bitsAt,emptyAt,List.append_nil] at first
  let reversed:=Function.update (Function.update cleared 3 []) 4 bits.reverse
  have second:=reverse_executes 15 4 1 (by decide) reversed
  have reverseAt : reversed 4=bits.reverse:=by simp [reversed]
  have seenAt : reversed 1=[]:=by simp [reversed,cleared]
  rw [reverseAt,seenAt,List.append_nil,List.reverse_reverse,List.length_reverse] at second
  have final : Function.update (Function.update reversed 4 []) 1 bits=Function.update store 1 bits:=by
    funext r
    fin_cases r <;> simp [reversed,cleared,passed,e3,e4]
  rw [final] at second
  have length : bits.length=(store 2).length:=RealizabilityVerifier.BitGraph.reachPass_length ..
  rw [length] at first second
  let S:=(store 0).length+(store 1).length+(store 2).length+1
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 11000*S^4;dsimp only [S] at linear one ⊢;omega,
    passing.sequence (clearing.sequence (first.sequence second))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def reachIterations (width : Nat) (arcs : List Bool) : Nat → List Bool → List Bool
  | 0,seen=>seen
  | count+1,seen=>reachIterations width arcs count (RealizabilityVerifier.BitGraph.reachPass width arcs seen)
theorem reachIterations_iterate (width : Nat) (arcs : List Bool) (source : Fin width) (start count : Nat) :
    reachIterations width arcs count (RealizabilityVerifier.BitGraph.iterate width arcs source start)=
      RealizabilityVerifier.BitGraph.iterate width arcs source (start+count):=by
  induction count generalizing start with
  | zero=>simp [reachIterations]
  | succ count ih=>
    rw [reachIterations,←RealizabilityVerifier.BitGraph.iterate,ih]
    congr 1
    omega
def reachIterationStore (store : Store 15) (count : Nat) : Store 15:=
  Function.update (Function.update store 8 []) 1
    (reachIterations (store 2).length (store 0) count (store 1))
theorem reachIteration_executes (store : Store 15) (counter : List Bool) (counted : store 8=counter)
    (seenBound : Nat) (seenLength : (store 1).length ≤ seenBound) (widthBound : (store 2).length ≤ seenBound)
    (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) (e13 : store 13=[])
    (e14 : store 14=[]) (e15 : store 15=[]) (e16 : store 16=[]) :
    ∃ time ≤ counter.length*(11000*((store 0).length+seenBound+(store 2).length+1)^4+2)+1,
      Executes (forEach 8 reachStepRoutine) store time (reachIterationStore store counter.length):=by
  induction counter generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (8:Fin 17) reachStepRoutine store counted
    have final : reachIterationStore store 0=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r8 : r=8 <;>
        simp [reachIterationStore,reachIterations,r1,r8,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit counter ih=>
    let consumed:=Function.update store 8 counter
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=reachStep_executes consumed
      (by simp [consumed,e3]) (by simp [consumed,e4]) (by simp [consumed,e5])
      (by simp [consumed,e6]) (by simp [consumed,e7]) (by simp [consumed,e9])
      (by simp [consumed,e10]) (by simp [consumed,e11]) (by simp [consumed,e12]) (by simp [consumed,e13])
      (by simp [consumed,e14]) (by simp [consumed,e15]) (by simp [consumed,e16])
    let middle:=Function.update consumed 1
      (RealizabilityVerifier.BitGraph.reachPass (store 2).length (store 0) (store 1))
    have actual : Function.update consumed 1
        (RealizabilityVerifier.BitGraph.reachPass (consumed 2).length (consumed 0) (consumed 1))=middle:=by
      simp [middle,consumed]
    rw [actual] at bodyStore
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,consumed])
      (by simpa [middle] using widthBound)
      (by simpa [middle,consumed] using widthBound)
      (by simp [middle,consumed,e3]) (by simp [middle,consumed,e4]) (by simp [middle,consumed,e5])
      (by simp [middle,consumed,e6]) (by simp [middle,consumed,e7]) (by simp [middle,consumed,e9])
      (by simp [middle,consumed,e10]) (by simp [middle,consumed,e11]) (by simp [middle,consumed,e12])
      (by simp [middle,consumed,e13]) (by simp [middle,consumed,e14]) (by simp [middle,consumed,e15])
      (by simp [middle,consumed,e16])
    have firstRun:=repeat_iteration (8:Fin 17) reachStepRoutine store bit counter counted bodyTime finishBody bodyRun bodyHalted
    have final : reachIterationStore middle counter.length=reachIterationStore store (bit::counter).length:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r8 : r=8 <;>
        simp [reachIterationStore,reachIterations,middle,consumed,r1,r8]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · simp only [middle,consumed,Function.update_of_ne (by decide : (0:Fin 17)≠1),
        Function.update_of_ne (by decide : (0:Fin 17)≠8),Function.update_of_ne (by decide : (2:Fin 17)≠1),
        Function.update_of_ne (by decide : (2:Fin 17)≠8)] at tailBound
      simp only [consumed,Function.update_of_ne (by decide : (0:Fin 17)≠8),
        Function.update_of_ne (by decide : (1:Fin 17)≠8),Function.update_of_ne (by decide : (2:Fin 17)≠8)] at bodyBound
      let S:=(store 0).length+seenBound+(store 2).length+1
      have bodyLimit : bodyTime ≤ 11000*S^4:=by
        apply bodyBound.trans
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
      change bodyTime+2+tailTime ≤ (bit::counter).length*(11000*S^4+2)+1
      change tailTime ≤ counter.length*(11000*S^4+2)+1 at tailBound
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
set_option maxHeartbeats 1000000
def reachInitialRoles : Fin 6 ↪ Fin 10:=⟨![1,2,3,4,5,6],by decide⟩
def reachInitialItem : Routine 8:=sequence (Compare.preservingLengthEquality 4 reachInitialRoles) (pushBit 2 true)
def reachInitialItemStore (store : Store 8) : Store 8:=
  Function.update (Function.update store 3 (decide ((store 1).length=(store 2).length)::store 3)) 2 (true::store 2)
theorem reachInitialItem_executes (store : Store 8) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[])
    (unary : store 2=List.replicate (store 2).length true) :
    ∃ time ≤ 6*((store 1).length+(store 2).length)+13,
      Executes reachInitialItem store time (reachInitialItemStore store):=by
  have comparing:=Compare.preservingLengthEquality_executes 4 reachInitialRoles store e4 e5 e6 unary
  have increment:=pushBit_executes (2:Fin 10) true
    (Function.update store 3 (decide ((store 1).length=(store 2).length)::store 3))
  have same : (Function.update store 3 (decide ((store 1).length=(store 2).length)::store 3)) 2=store 2:=by simp
  rw [same] at increment
  have bound:=Compare.preservingLengthEqualityCost_le (store 1) (store 2)
  exact ⟨_,by change Compare.preservingLengthEqualityCost (store 1) (store 2)+1+1 ≤ _;omega,
    comparing.sequence increment⟩
def reachInitialValues (source : Nat) : Nat → Nat → List Bool
  | _,0=>[]
  | start,count+1=>decide (source=start)::reachInitialValues source (start+1) count
@[simp] theorem reachInitialValues_length (source start count : Nat) :
    (reachInitialValues source start count).length=count:=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>simp [reachInitialValues,ih]
def reachInitialLoopStore (store : Store 8) (counter : List Bool) : Store 8:=
  Function.update (Function.update (Function.update store 8 [])
    3 ((reachInitialValues (store 1).length (store 2).length counter.length).reverse++store 3))
    2 (List.replicate counter.length true++store 2)
theorem reachInitialLoop_executes (store : Store 8) (counter : List Bool) (counted : store 8=counter)
    (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[])
    (unary : store 2=List.replicate (store 2).length true) :
    ∃ time ≤ counter.length*(6*((store 1).length+(store 2).length+counter.length)+15)+1,
      Executes (forEach 8 reachInitialItem) store time (reachInitialLoopStore store counter):=by
  induction counter generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (8:Fin 10) reachInitialItem store counted
    have final : reachInitialLoopStore store []=store:=by
      funext r
      by_cases r2 : r=2 <;> by_cases r3 : r=3 <;> by_cases r8 : r=8 <;>
        simp [reachInitialLoopStore,reachInitialValues,r2,r3,r8,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit counter ih=>
    let consumed:=Function.update store 8 counter
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=reachInitialItem_executes consumed
      (by simp [consumed,e4]) (by simp [consumed,e5]) (by simp [consumed,e6]) (by simpa [consumed] using unary)
    let middle:=reachInitialItemStore consumed
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,reachInitialItemStore,consumed]) (by simp [middle,reachInitialItemStore,consumed,e4])
      (by simp [middle,reachInitialItemStore,consumed,e5]) (by simp [middle,reachInitialItemStore,consumed,e6])
      (by simp only [middle,reachInitialItemStore,Function.update_self,List.length_cons,List.replicate_succ];
          simpa [consumed] using unary)
    have firstRun:=repeat_iteration (8:Fin 10) reachInitialItem store bit counter counted bodyTime finishBody bodyRun bodyHalted
    have final : reachInitialLoopStore middle counter=reachInitialLoopStore store (bit::counter):=by
      funext r
      by_cases r2 : r=2 <;> by_cases r3 : r=3 <;> by_cases r8 : r=8 <;>
        simp [reachInitialLoopStore,middle,reachInitialItemStore,consumed,reachInitialValues,r2,r3,r8,
          List.replicate_succ',List.append_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have tailSize : (middle 1).length+(middle 2).length+counter.length=
          (store 1).length+(store 2).length+(bit::counter).length:=by
        simp [middle,reachInitialItemStore,consumed];omega
      rw [tailSize] at tailBound
      simp only [consumed,Function.update_of_ne (by decide : (1:Fin 10)≠8),
        Function.update_of_ne (by decide : (2:Fin 10)≠8)] at bodyBound
      let S:=(store 1).length+(store 2).length+(bit::counter).length
      have bodyLimit : bodyTime ≤ 6*S+13:=by dsimp only [S];omega
      change bodyTime+2+tailTime ≤ (bit::counter).length*(6*S+15)+1
      change tailTime ≤ counter.length*(6*S+15)+1 at tailBound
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
set_option maxHeartbeats 1000000
theorem reachInitialValues_map (source start count : Nat) :
    reachInitialValues source start count=(List.range count).map (fun offset=>decide (source=start+offset)):=by
  induction count generalizing start with
  | zero=>rfl
  | succ count ih=>
    simp only [reachInitialValues,ih,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
    congr 1
    apply congrArg (fun f=>(List.range count).map f)
    funext offset
    rw [show start+1+offset=start+(offset+1) by omega]
    rfl
theorem reachInitialValues_initial (width : Nat) (source : Fin width) :
    reachInitialValues source.val 0 width=RealizabilityVerifier.BitGraph.initial width source:=by
  rw [reachInitialValues_map]
  apply List.ext_getElem
  · simp [RealizabilityVerifier.BitGraph.initial]
  · intro i left right
    have inside : i<width:=by simpa using left
    simp only [List.getElem_map,List.getElem_range,Nat.zero_add]
    have same:=RealizabilityVerifier.BitGraph.initial_at width source ⟨i,inside⟩
    rw [RealizabilityVerifier.BitGraph.bitAt,List.getElem?_eq_getElem right,Option.getD_some] at same
    rw [same]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,Fin.ext_iff]
    omega
def reachInitialRoutine : Routine 8:=sequence (ofProgram (ListPrograms.copyProgram 7 0 8 7))
  (sequence (forEach 8 reachInitialItem)
    (sequence (ofProgram (ListPrograms.reverseProgram 8 3 9)) (clear 2)))
theorem reachInitial_executes (store : Store 8)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[])
    (e7 : store 7=[]) (e8 : store 8=[]) (e9 : store 9=[]) :
    ∃ time ≤ 40*((store 0).length+(store 1).length+1)^2,
      Executes reachInitialRoutine store time
        (Function.update store 9 (reachInitialValues (store 1).length 0 (store 0).length)):=by
  have copying:=copy_executes 7 0 8 7 (by decide) (by decide) (by decide) store e7
  rw [e8,List.append_nil] at copying
  let prepared:=Function.update store 8 (store 0)
  obtain ⟨loopTime,loopBound,loopRun⟩:=reachInitialLoop_executes prepared (store 0)
    (by simp [prepared]) (by simp [prepared,e4]) (by simp [prepared,e5])
    (by simp [prepared,e6]) (by simp [prepared,e2])
  let scanned:=reachInitialLoopStore prepared (store 0)
  have reversing:=reverse_executes 8 3 9 (by decide) scanned
  have valuesAt : scanned 3=(reachInitialValues (store 1).length 0 (store 0).length).reverse:=by
    simp [scanned,reachInitialLoopStore,prepared,e2,e3]
  have outputAt : scanned 9=[]:=by simp [scanned,reachInitialLoopStore,prepared,e9]
  rw [valuesAt,outputAt,List.append_nil,List.reverse_reverse,List.length_reverse,reachInitialValues_length] at reversing
  let reversed:=Function.update (Function.update scanned 3 []) 9 (reachInitialValues (store 1).length 0 (store 0).length)
  have cleaning:=clear_executes (2:Fin 10) reversed
  have indexAt : reversed 2=List.replicate (store 0).length true:=by
    simp [reversed,scanned,reachInitialLoopStore,prepared,e2]
  rw [indexAt,List.length_replicate] at cleaning
  have final : Function.update reversed 2 []=Function.update store 9 (reachInitialValues (store 1).length 0 (store 0).length):=by
    funext r
    fin_cases r <;> simp [reversed,scanned,reachInitialLoopStore,prepared,e2,e3,e8]
  rw [final] at cleaning
  have loopLimit : loopTime ≤ (store 0).length*(6*((store 1).length+(store 0).length)+15)+1:=by
    simpa [prepared,e2] using loopBound
  let S:=(store 0).length+(store 1).length+1
  have width : (store 0).length ≤ S:=by dsimp only [S];omega
  have base : (store 1).length+(store 0).length ≤ S:=by dsimp only [S];omega
  have bound : loopTime ≤ 6*S^2+15*S+1:=by
    have b : loopTime ≤ S*(6*S+15)+1:=by
      apply loopLimit.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul width (Nat.add_le_add_right (Nat.mul_le_mul_left _ base) 15)) 1
    have expansion (x : Nat) : x*(6*x+15)+1=6*x^2+15*x+1:=by ring
    exact expansion S ▸ b
  have linear : S ≤ S^2:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^2:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 40*S^2;dsimp only [S] at bound linear one ⊢;omega,
    copying.sequence (loopRun.sequence (reversing.sequence cleaning))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def sourceInitialRoles : Fin 10 ↪ Fin 18:=⟨![2,17,14,16,4,5,6,12,15,1],by decide⟩
def sourceIterationRoles : Fin 17 ↪ Fin 18 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 18=>r.val) equal
def sourceInitial : Routine 16:=mapRegisters sourceInitialRoles reachInitialRoutine
def sourceIteration : Routine 16:=mapRegisters sourceIterationRoles (forEach 8 reachStepRoutine)
theorem sourceInitial_executes (store : Store 16)
    (empty : ∀ r : Fin 18, r ≠ 0 → r ≠ 2 → r ≠ 17 → store r = []) :
    ∃ time ≤ 40*((store 2).length+(store 17).length+1)^2,
      Executes sourceInitial store time (Function.update store 1 (reachInitialValues (store 17).length 0 (store 2).length)):=by
  let original:Store 8:=store ∘ sourceInitialRoles
  have e (r : Fin 18) (a : r≠0) (b : r≠2) (c : r≠17):=empty r a b c
  obtain ⟨time,bound,ran⟩:=reachInitial_executes original
    (e 14 (by decide) (by decide) (by decide)) (e 16 (by decide) (by decide) (by decide))
    (e 4 (by decide) (by decide) (by decide)) (e 5 (by decide) (by decide) (by decide))
    (e 6 (by decide) (by decide) (by decide)) (e 12 (by decide) (by decide) (by decide))
    (e 15 (by decide) (by decide) (by decide)) (e 1 (by decide) (by decide) (by decide))
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame reachInitialRoutine sourceInitialRoles store _ original _ time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,sourceInitialRoles]
  · intro r outside
    have ne : r≠1:=by intro same;subst r;exact outside 9 rfl
    simp [ne]
theorem sourceIteration_executes (store : Store 16) (counter : List Bool) (counted : store 8=counter)
    (seenLength : (store 1).length=(store 2).length)
    (empty : ∀ r : Fin 18, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 17 → store r = []) :
    ∃ time ≤ counter.length*(11000*((store 0).length+2*(store 2).length+1)^4+2)+1,
      Executes sourceIteration store time (Function.update (Function.update store 8 []) 1
        (reachIterations (store 2).length (store 0) counter.length (store 1))):=by
  let original:Store 15:=store ∘ sourceIterationRoles
  have e (r : Fin 18) (a : r≠0) (b : r≠1) (c : r≠2) (d : r≠8) (f : r≠17):=empty r a b c d f
  obtain ⟨time,bound,ran⟩:=reachIteration_executes original counter counted (store 2).length
    seenLength.le (le_refl _)
    (e 3 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 4 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 5 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 6 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 7 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 9 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 10 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 11 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 12 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 13 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 14 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 15 (by decide) (by decide) (by decide) (by decide) (by decide))
    (e 16 (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨time,?_,?_⟩
  · simpa [original,sourceIterationRoles,Nat.two_mul,Nat.add_assoc] using bound
  · apply relocate_executes_frame (forEach 8 reachStepRoutine) sourceIterationRoles store _ original
      (reachIterationStore original counter.length) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [original,sourceIterationRoles,reachIterationStore]
    · intro r outside
      have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
      have n8 : r≠8:=by intro same;subst r;exact outside 8 rfl
      simp [n1,n8]
def reachSourceRoutine : Routine 16:=sequence sourceInitial
  (sequence (ofProgram (ListPrograms.copyProgram 15 2 8 12)) sourceIteration)
def reachSourceBits (store : Store 16) : List Bool:=
  reachIterations (store 2).length (store 0) (store 2).length
    (reachInitialValues (store 17).length 0 (store 2).length)
theorem reachSource_executes (store : Store 16)
    (empty : ∀ r : Fin 18, r ≠ 0 → r ≠ 2 → r ≠ 17 → store r = []) :
    ∃ time ≤ 200000*((store 0).length+(store 2).length+(store 17).length+1)^5,
      Executes reachSourceRoutine store time (Function.update store 1 (reachSourceBits store)):=by
  obtain ⟨initialTime,initialBound,initialRun⟩:=sourceInitial_executes store empty
  let initialized:=Function.update store 1 (reachInitialValues (store 17).length 0 (store 2).length)
  have copying:=copy_executes 15 2 8 12 (by decide) (by decide) (by decide) initialized
    (by simp [initialized,empty 12 (by decide) (by decide) (by decide)])
  have widthAt : initialized 2=store 2:=by simp [initialized]
  have countAt : initialized 8=[]:=by simp [initialized,empty 8 (by decide) (by decide) (by decide)]
  rw [widthAt,countAt,List.append_nil] at copying
  let prepared:=Function.update initialized 8 (store 2)
  obtain ⟨loopTime,loopBound,loopRun⟩:=sourceIteration_executes prepared (store 2)
    (by simp [prepared]) (by simp [prepared,initialized])
    (by intro r n0 n1 n2 n8 n17;simp [prepared,initialized,n1,n8,empty r n0 n2 n17])
  have final : Function.update (Function.update prepared 8 []) 1
      (reachIterations (prepared 2).length (prepared 0) (store 2).length (prepared 1))=
        Function.update store 1 (reachSourceBits store):=by
    funext r
    by_cases n1 : r=1 <;> by_cases n8 : r=8 <;>
      simp [prepared,initialized,reachSourceBits,n1,n8,empty 8 (by decide) (by decide) (by decide)]
  rw [final] at loopRun
  have loopLimit : loopTime ≤ (store 2).length*(11000*((store 0).length+2*(store 2).length+1)^4+2)+1:=by
    simpa [prepared,initialized] using loopBound
  let S:=(store 0).length+(store 2).length+(store 17).length+1
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have width : (store 2).length ≤ S:=by dsimp only [S];omega
  have base : (store 0).length+2*(store 2).length+1 ≤ 2*S:=by dsimp only [S];omega
  have initialBase : (store 2).length+(store 17).length+1 ≤ S:=by dsimp only [S];omega
  have initialLimit : initialTime ≤ 40*S^5:=by
    apply initialBound.trans
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left initialBase 2).trans (Nat.pow_le_pow_right positive (by decide)))
  have loopLimit' : loopTime ≤ 176000*S^5+2*S+1:=by
    have b : loopTime ≤ S*(11000*(2*S)^4+2)+1:=by
      apply loopLimit.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul width
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 4)) 2)) 1
    have expansion (x : Nat) : x*(11000*(2*x)^4+2)+1=176000*x^5+2*x+1:=by ring
    exact expansion S ▸ b
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _ ≤ 200000*S^5;dsimp only [S] at initialLimit loopLimit' linear one ⊢;omega,
    initialRun.sequence (copying.sequence loopRun)⟩
theorem reachSourceBits_iterate (store : Store 16) (inside : (store 17).length<(store 2).length) :
    reachSourceBits store=RealizabilityVerifier.BitGraph.iterate (store 2).length (store 0)
      ⟨(store 17).length,inside⟩ (store 2).length:=by
  unfold reachSourceBits
  rw [reachInitialValues_initial _ ⟨(store 17).length,inside⟩]
  simpa only [RealizabilityVerifier.BitGraph.iterate,Nat.zero_add] using
    reachIterations_iterate (store 2).length (store 0) ⟨(store 17).length,inside⟩ 0 (store 2).length
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def implicationItem : Routine 2 where
  states:=7
  code control:=match control.val with
    | 0=>.pop 0 1 1 2
    | 1=>.pop 1 3 3 3
    | 2=>.pop 1 4 4 3
    | 3=>.pop 3 5 5 6
    | 4=>.pop 3 5 5 5
    | 5=>.push 3 false 7
    | 6=>.push 3 true 7
    | _=>.halt
def implicationItemStore (store : Store 2) (value : Bool) (tail : List Bool) : Store 2:=
  Function.update (Function.update (Function.update store 0 (store 0).tail) 1 (store 1).tail) 3
    ((value && (!(store 0).headD false || (store 1).headD false))::tail)
theorem implicationItem_executes (store : Store 2) (value : Bool) (tail : List Bool)
    (accumulated : store 3=value::tail) :
    Executes implicationItem store 4 (implicationItemStore store value tail):=by
  refine ⟨⟨7,_⟩,?_,rfl,rfl⟩
  cases first : store 0 with
  | nil=>
    cases second : store 1 with
    | nil=>cases value <;> simp [Machine.run,step,implicationItem,program,first,second,accumulated] <;>
        (funext r;fin_cases r <;> simp_all [Function.update] <;> rfl)
    | cons b bs=>cases b <;> cases value <;> simp [Machine.run,step,implicationItem,program,first,second,accumulated] <;>
        (funext r;fin_cases r <;> simp_all [Function.update] <;> rfl)
  | cons a as=>
    cases second : store 1 with
    | nil=>cases a <;> cases value <;> simp [Machine.run,step,implicationItem,program,first,second,accumulated] <;>
        (funext r;fin_cases r <;> simp_all [Function.update] <;> rfl)
    | cons b bs=>cases a <;> cases b <;> cases value <;> simp [Machine.run,step,implicationItem,program,first,second,accumulated] <;>
        (funext r;fin_cases r <;> simp_all [Function.update] <;> rfl)
def implicationFold : Nat → List Bool → List Bool → Bool → Bool
  | 0,_,_,value=>value
  | count+1,active,seen,value=>implicationFold count active.tail seen.tail
      (value && (!active.headD false || seen.headD false))
def implicationLoopStore (store : Store 2) (count : Nat) (value : Bool) (tail : List Bool) : Store 2:=
  Function.update (Function.update (Function.update (Function.update store 2 [])
    0 ((store 0).drop count)) 1 ((store 1).drop count)) 3
    (implicationFold count (store 0) (store 1) value::tail)
theorem implicationLoop_executes (store : Store 2) (counter : List Bool) (counted : store 2=counter)
    (value : Bool) (tail : List Bool) (accumulated : store 3=value::tail) :
    Executes (forEach 2 implicationItem) store (6*counter.length+1)
      (implicationLoopStore store counter.length value tail):=by
  induction counter generalizing store value with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (2:Fin 4) implicationItem store counted
    have final : implicationLoopStore store 0 value tail=store:=by
      funext r
      fin_cases r <;> simp [implicationLoopStore,implicationFold,counted,accumulated]
    exact ⟨⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit counter ih=>
    let consumed:=Function.update store 2 counter
    obtain ⟨finishBody,bodyRun,bodyHalted,bodyStore⟩:=implicationItem_executes consumed value tail
      (by simp [consumed,accumulated])
    let middle:=implicationItemStore consumed value tail
    let next:=value && (!(store 0).headD false || (store 1).headD false)
    obtain ⟨finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,implicationItemStore,consumed]) next
      (by simp [middle,implicationItemStore,consumed,next])
    have firstRun:=repeat_iteration (2:Fin 4) implicationItem store bit counter counted 4 finishBody bodyRun bodyHalted
    have final : implicationLoopStore middle counter.length next tail=
        implicationLoopStore store (bit::counter).length value tail:=by
      funext r
      fin_cases r <;> simp [implicationLoopStore,implicationFold,middle,implicationItemStore,consumed,next,
        List.drop_tail]
    refine ⟨finishTail,?_,tailHalted,tailStore.trans final⟩
    rw [List.length_cons,show 6*(counter.length+1)+1=4+2+(6*counter.length+1) by omega,
      Machine.run_add,firstRun,Option.bind_some,bodyStore]
    exact tailRun
theorem implicationFold_all (count : Nat) (active seen : List Bool) (value : Bool) :
    implicationFold count active seen value=
      (value && (List.range count).all (fun i=>!RealizabilityVerifier.BitGraph.bitAt active i ||
        RealizabilityVerifier.BitGraph.bitAt seen i)):=by
  induction count generalizing active seen value with
  | zero=>simp [implicationFold]
  | succ count ih=>
    rw [implicationFold,ih]
    simp only [List.range_succ_eq_map,List.all_cons,List.all_map,Bool.and_assoc]
    congr 2
    · cases active <;> cases seen <;> rfl
    · apply congrArg (fun f=>(List.range count).all f)
      funext i
      simp [RealizabilityVerifier.BitGraph.bitAt,List.getElem?_tail]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def activeScanRoles : Fin 4 ↪ Fin 7:=⟨![4,1,5,3],by decide⟩
def activeScan : Routine 5:=mapRegisters activeScanRoles (forEach 2 implicationItem)
theorem activeScan_executes (store : Store 5) (counter : List Bool) (counted : store 5=counter)
    (value : Bool) (tail : List Bool) (accumulated : store 3=value::tail) :
    Executes activeScan store (6*counter.length+1)
      (Function.update (Function.update (Function.update (Function.update store 5 [])
        4 ((store 4).drop counter.length)) 1 ((store 1).drop counter.length))
        3 (implicationFold counter.length (store 4) (store 1) value::tail)):=by
  let original:Store 2:=store ∘ activeScanRoles
  have ran:=implicationLoop_executes original counter counted value tail accumulated
  apply relocate_executes_frame (forEach 2 implicationItem) activeScanRoles store _ original
    (implicationLoopStore original counter.length value tail) _ rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,activeScanRoles,implicationLoopStore]
  · intro r outside
    have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
    have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
    have n4 : r≠4:=by intro same;subst r;exact outside 0 rfl
    have n5 : r≠5:=by intro same;subst r;exact outside 2 rfl
    simp [n1,n3,n4,n5]
def activeCheck : Routine 5:=sequence (ofProgram (ListPrograms.copyProgram 4 0 4 6))
  (sequence (ofProgram (ListPrograms.copyProgram 4 2 5 6))
    (sequence activeScan (clear 4)))
theorem activeCheck_executes (store : Store 5) (value : Bool) (tail : List Bool)
    (accumulated : store 3=value::tail) (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) :
    ∃ time ≤ 6*(store 0).length+11*(store 2).length+10,
      Executes activeCheck store time (Function.update (Function.update store 1 ((store 1).drop (store 2).length))
        3 (implicationFold (store 2).length (store 0) (store 1) value::tail)):=by
  have first:=copy_executes 4 0 4 6 (by decide) (by decide) (by decide) store e6
  rw [e4,List.append_nil] at first
  let copied:=Function.update store 4 (store 0)
  have second:=copy_executes 4 2 5 6 (by decide) (by decide) (by decide) copied (by simp [copied,e6])
  have widthAt : copied 2=store 2:=by simp [copied]
  have counterAt : copied 5=[]:=by simp [copied,e5]
  rw [widthAt,counterAt,List.append_nil] at second
  let prepared:=Function.update copied 5 (store 2)
  have scanning:=activeScan_executes prepared (store 2) (by simp [prepared]) value tail
    (by simp [prepared,copied,accumulated])
  let scanned:=Function.update (Function.update (Function.update (Function.update prepared 5 [])
    4 ((prepared 4).drop (store 2).length)) 1 ((prepared 1).drop (store 2).length))
    3 (implicationFold (store 2).length (prepared 4) (prepared 1) value::tail)
  have clearing:=clear_executes (4:Fin 7) scanned
  have activeAt : scanned 4=(store 0).drop (store 2).length:=by simp [scanned,prepared,copied]
  rw [activeAt] at clearing
  have final : Function.update scanned 4 []=
      Function.update (Function.update store 1 ((store 1).drop (store 2).length))
        3 (implicationFold (store 2).length (store 0) (store 1) value::tail):=by
    funext r
    fin_cases r <;> simp [scanned,prepared,copied,e4,e5]
  rw [final] at clearing
  have remaining : ((store 0).drop (store 2).length).length ≤ (store 0).length:=by simp
  exact ⟨_,by omega,first.sequence (second.sequence (scanning.sequence clearing))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def rowSourceRoles : Fin 18 ↪ Fin 24 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 24=>r.val) equal
def rowSeen (width : Nat) (arcs : List Bool) (source : Nat) : List Bool:=
  reachIterations width arcs width (reachInitialValues source 0 width)
theorem reachIterations_length (width count : Nat) (arcs seen : List Bool) (length : seen.length=width) :
    (reachIterations width arcs count seen).length=width:=by
  induction count generalizing seen with
  | zero=>exact length
  | succ count ih=>exact ih _ (RealizabilityVerifier.BitGraph.reachPass_length ..)
@[simp] theorem rowSeen_length (width : Nat) (arcs : List Bool) (source : Nat) :
    (rowSeen width arcs source).length=width:=
  reachIterations_length width width arcs (reachInitialValues source 0 width) (reachInitialValues_length source 0 width)
def RowEmpty (store : Store 22) : Prop:=
  ∀ r : Fin 24, r ≠ 0 → r ≠ 2 → r ≠ 17 → r ≠ 18 → r ≠ 19 → r ≠ 23 → store r=[]
def rowSource : Routine 22:=mapRegisters rowSourceRoles reachSourceRoutine
theorem rowSource_executes (store : Store 22) (empty : RowEmpty store) :
    ∃ time ≤ 200000*((store 0).length+(store 2).length+(store 17).length+1)^5,
      Executes rowSource store time (Function.update store 1 (rowSeen (store 2).length (store 0) (store 17).length)):=by
  let original:Store 16:=store ∘ rowSourceRoles
  have originalEmpty : ∀ r : Fin 18, r ≠ 0 → r ≠ 2 → r ≠ 17 → original r=[]:=by
    intro r n0 n2 n17
    apply empty (rowSourceRoles r)
    · intro equal;apply n0;exact Fin.ext (congrArg (fun t : Fin 24=>t.val) equal)
    · intro equal;apply n2;exact Fin.ext (congrArg (fun t : Fin 24=>t.val) equal)
    · intro equal;apply n17;exact Fin.ext (congrArg (fun t : Fin 24=>t.val) equal)
    · intro equal;have h:=congrArg Fin.val equal;dsimp [rowSourceRoles] at h;omega
    · intro equal;have h:=congrArg Fin.val equal;dsimp [rowSourceRoles] at h;omega
    · intro equal;have h:=congrArg Fin.val equal;dsimp [rowSourceRoles] at h;omega
  obtain ⟨time,bound,ran⟩:=reachSource_executes original originalEmpty
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame reachSourceRoutine rowSourceRoles store _ original _ time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,rowSourceRoles,reachSourceBits,rowSeen]
  · intro r outside
    have ne : r≠1:=by intro same;subst r;exact outside 1 rfl
    simp [ne]
def rowActiveRoles : Fin 7 ↪ Fin 24:=⟨![18,1,2,21,20,8,12],by decide⟩
def rowActive : Routine 22:=mapRegisters rowActiveRoles activeCheck
theorem rowActive_executes (store : Store 22) (value : Bool) (tail : List Bool)
    (accumulated : store 21=value::tail) (e20 : store 20=[]) (e8 : store 8=[]) (e12 : store 12=[])
    (length : (store 1).length=(store 2).length) :
    ∃ time ≤ 6*(store 18).length+11*(store 2).length+10,
      Executes rowActive store time (Function.update (Function.update store 1 [])
        21 (implicationFold (store 2).length (store 18) (store 1) value::tail)):=by
  let original:Store 5:=store ∘ rowActiveRoles
  obtain ⟨time,bound,ran⟩:=activeCheck_executes original value tail accumulated e20 e8 e12
  have dropped : (original 1).drop (original 2).length=[]:=by
    change (store 1).drop (store 2).length=[]
    rw [←length,List.drop_length]
  rw [dropped] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame activeCheck rowActiveRoles store _ original _ time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,rowActiveRoles]
  · intro r outside
    have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
    have n21 : r≠21:=by intro same;subst r;exact outside 3 rfl
    simp [n1,n21]
def rowReachable (store : Store 22) : Bool:=
  implicationFold (store 2).length (store 18)
    (rowSeen (store 2).length (store 0) (store 17).length) true
def rowPrepare : Routine 22:=sequence rowSource (sequence (pushBit 21 true) rowActive)
theorem rowPrepare_executes (store : Store 22) (empty : RowEmpty store) :
    ∃ time ≤ 201000*((store 0).length+(store 18).length+(store 2).length+(store 17).length+1)^5,
      Executes rowPrepare store time (Function.update store 21 [rowReachable store]):=by
  obtain ⟨sourceTime,sourceBound,sourceRun⟩:=rowSource_executes store empty
  let reached:=Function.update store 1 (rowSeen (store 2).length (store 0) (store 17).length)
  have initializing:=pushBit_executes (21:Fin 24) true reached
  have empty21 : reached 21=[]:=by simp [reached,empty 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [empty21] at initializing
  let prepared:=Function.update reached 21 [true]
  obtain ⟨activeTime,activeBound,activeRun⟩:=rowActive_executes prepared true [] (by simp [prepared])
    (by simp [prepared,reached,empty 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,reached,empty 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,reached,empty 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,reached])
  have final : Function.update (Function.update prepared 1 []) 21
      (implicationFold (prepared 2).length (prepared 18) (prepared 1) true::[])=
        Function.update store 21 [rowReachable store]:=by
    funext r
    by_cases n1 : r=1 <;> by_cases n21 : r=21 <;>
      simp [prepared,reached,rowReachable,n1,n21,
        empty 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [final] at activeRun
  have activeLimit : activeTime ≤ 6*(store 18).length+11*(store 2).length+10:=by
    simpa [prepared,reached] using activeBound
  let S:=(store 0).length+(store 18).length+(store 2).length+(store 17).length+1
  have sourceLimit : sourceTime ≤ 200000*S^5:=by
    apply sourceBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 5)
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 201000*S^5;dsimp only [S] at sourceLimit linear one ⊢;omega,
    sourceRun.sequence (initializing.sequence activeRun)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def rowLookupRoles : Fin 7 ↪ Fin 24:=⟨![18,17,22,6,9,10,11],by decide⟩
def rowFinish : Routine 22:=sequence (bitLookup 17 rowLookupRoles)
  (sequence (negateFlag 22 22)
    (sequence (BooleanFold.single .disjunction 22 21)
      (sequence (BooleanFold.single .conjunction 21 19) (pushBit 17 true))))
def rowFinishStore (store : Store 22) (value row : Bool) (tail : List Bool) : Store 22:=
  Function.update (Function.update (Function.update (Function.update store 21 []) 22 [])
    19 ((value && (!RealizabilityVerifier.BitGraph.bitAt (store 18) (store 17).length || row))::tail))
    17 (true::store 17)
theorem rowFinish_executes (store : Store 22) (value row : Bool) (tail : List Bool)
    (globalFlag : store 19=value::tail) (rowFlag : store 21=[row]) (e22 : store 22=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) :
    ∃ time ≤ 40*((store 18).length+(store 17).length+1),
      Executes rowFinish store time (rowFinishStore store value row tail):=by
  obtain ⟨readTime,readBound,reading⟩:=bitLookup_executes 17 rowLookupRoles store e9 e10 e11
  change readTime ≤ 6*(store 18).length+7*(store 17).length+16 at readBound
  let bit:=RealizabilityVerifier.BitGraph.bitAt (store 18) (store 17).length
  change Executes (bitLookup 17 rowLookupRoles) store readTime
    (Function.update store 22 (bit::store 22)) at reading
  rw [e22] at reading
  let read:=Function.update store 22 [bit]
  have negating:=negateFlag_executes 22 22 read bit [] (by simp [read])
  let negated:=Function.update read 22 [!bit]
  have disjoining:=BooleanFold.single_executes .disjunction (22:Fin 24) 21 (by decide) negated
    (!bit) row [] [] (by simp [negated]) (by simp [negated,read,rowFlag])
  let disjoined:=BooleanFold.updated (22:Fin 24) 21 negated [] (BooleanFold.operation .disjunction row (!bit)) []
  have conjoining:=BooleanFold.single_executes .conjunction (21:Fin 24) 19 (by decide) disjoined
    (row || !bit) value [] tail (by simp [disjoined,BooleanFold.updated,BooleanFold.operation])
    (by simp [disjoined,BooleanFold.updated,negated,read,globalFlag])
  let conjoined:=BooleanFold.updated (21:Fin 24) 19 disjoined []
    (BooleanFold.operation .conjunction value (row || !bit)) tail
  have increment:=pushBit_executes (17:Fin 24) true conjoined
  have sourceAt : conjoined 17=store 17:=by
    simp [conjoined,disjoined,BooleanFold.updated,negated,read]
  rw [sourceAt] at increment
  have final : Function.update conjoined 17 (true::store 17)=rowFinishStore store value row tail:=by
    funext r
    by_cases n17 : r=17 <;> by_cases n19 : r=19 <;> by_cases n21 : r=21 <;> by_cases n22 : r=22 <;>
      simp [conjoined,disjoined,BooleanFold.updated,BooleanFold.operation,negated,read,bit,
        rowFinishStore,n17,n19,n21,n22,Bool.or_comm]
  rw [final] at increment
  exact ⟨_,by omega,reading.sequence (negating.sequence (disjoining.sequence (conjoining.sequence increment)))⟩
def rowValue (store : Store 22) : Bool:=
  !RealizabilityVerifier.BitGraph.bitAt (store 18) (store 17).length || rowReachable store
def rowItemStore (store : Store 22) (value : Bool) (tail : List Bool) : Store 22:=
  Function.update (Function.update store 19 ((value && rowValue store)::tail)) 17 (true::store 17)
def rowItem : Routine 22:=sequence rowPrepare rowFinish
theorem rowItem_executes (store : Store 22) (value : Bool) (tail : List Bool)
    (accumulated : store 19=value::tail) (empty : RowEmpty store) :
    ∃ time ≤ 202000*((store 0).length+(store 18).length+(store 2).length+(store 17).length+1)^5,
      Executes rowItem store time (rowItemStore store value tail):=by
  obtain ⟨prepareTime,prepareBound,preparing⟩:=rowPrepare_executes store empty
  let prepared:=Function.update store 21 [rowReachable store]
  obtain ⟨finishTime,finishBound,finishing⟩:=rowFinish_executes prepared value (rowReachable store) tail
    (by simp [prepared,accumulated]) (by simp [prepared])
    (by simp [prepared,empty 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,empty 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,empty 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [prepared,empty 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  have final : rowFinishStore prepared value (rowReachable store) tail=rowItemStore store value tail:=by
    funext r
    by_cases n17 : r=17 <;> by_cases n19 : r=19 <;> by_cases n21 : r=21 <;> by_cases n22 : r=22 <;>
      simp [prepared,rowFinishStore,rowItemStore,rowValue,n17,n19,n21,n22,
        empty 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        empty 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rw [final] at finishing
  have finishLimit : finishTime ≤ 40*((store 18).length+(store 17).length+1):=by
    simpa [prepared] using finishBound
  let S:=(store 0).length+(store 18).length+(store 2).length+(store 17).length+1
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 202000*S^5;dsimp only [S] at linear one ⊢;omega,
    preparing.sequence finishing⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def checkSource (width : Nat) (arcs active : List Bool) (source : Nat) : Bool:=
  !RealizabilityVerifier.BitGraph.bitAt active source || implicationFold width active (rowSeen width arcs source) true
def rowsFold (width : Nat) (arcs active : List Bool) : Nat → Nat → Bool → Bool
  | _,0,value=>value
  | start,count+1,value=>rowsFold width arcs active (start+1) count (value && checkSource width arcs active start)
def rowsStore (store : Store 22) (count : Nat) (value : Bool) (tail : List Bool) : Store 22:=
  Function.update (Function.update (Function.update store 23 [])
    19 (rowsFold (store 2).length (store 0) (store 18) (store 17).length count value::tail))
    17 (List.replicate count true++store 17)
theorem rows_executes (store : Store 22) (counter : List Bool) (counted : store 23=counter)
    (value : Bool) (tail : List Bool) (accumulated : store 19=value::tail) (empty : RowEmpty store) :
    ∃ time ≤ counter.length*(202000*((store 0).length+(store 18).length+(store 2).length+
        (store 17).length+counter.length+1)^5+2)+1,
      Executes (forEach 23 rowItem) store time (rowsStore store counter.length value tail):=by
  induction counter generalizing store value with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 24) rowItem store counted
    have final : rowsStore store 0 value tail=store:=by
      funext r
      by_cases n17 : r=17 <;> by_cases n19 : r=19 <;> by_cases n23 : r=23 <;>
        simp [rowsStore,rowsFold,n17,n19,n23,counted,accumulated]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit counter ih=>
    let consumed:=Function.update store 23 counter
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=rowItem_executes consumed value tail
      (by simp [consumed,accumulated])
      (by intro r n0 n2 n17 n18 n19 n23;simp [consumed,n23,empty r n0 n2 n17 n18 n19 n23])
    let middle:=rowItemStore consumed value tail
    let next:=value && checkSource (store 2).length (store 0) (store 18) (store 17).length
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,rowItemStore,consumed]) next
      (by simp [middle,rowItemStore,consumed,rowValue,rowReachable,next,checkSource])
      (by intro r n0 n2 n17 n18 n19 n23;
          simp [middle,rowItemStore,consumed,n17,n19,n23,empty r n0 n2 n17 n18 n19 n23])
    have firstRun:=repeat_iteration (23:Fin 24) rowItem store bit counter counted bodyTime finishBody bodyRun bodyHalted
    have final : rowsStore middle counter.length next tail=rowsStore store (bit::counter).length value tail:=by
      funext r
      by_cases n17 : r=17 <;> by_cases n19 : r=19 <;> by_cases n23 : r=23 <;>
        simp [rowsStore,rowsFold,middle,rowItemStore,consumed,next,n17,n19,n23,
          List.replicate_succ',List.append_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have tailSize : (middle 0).length+(middle 18).length+(middle 2).length+
          (middle 17).length+counter.length+1=
          (store 0).length+(store 18).length+(store 2).length+(store 17).length+(bit::counter).length+1:=by
        simp [middle,rowItemStore,consumed];omega
      rw [tailSize] at tailBound
      simp only [consumed,Function.update_of_ne (by decide : (0:Fin 24)≠23),
        Function.update_of_ne (by decide : (18:Fin 24)≠23),Function.update_of_ne (by decide : (2:Fin 24)≠23),
        Function.update_of_ne (by decide : (17:Fin 24)≠23)] at bodyBound
      let S:=(store 0).length+(store 18).length+(store 2).length+(store 17).length+(bit::counter).length+1
      have bodyLimit : bodyTime ≤ 202000*S^5:=by
        apply bodyBound.trans
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 5)
      change bodyTime+2+tailTime ≤ (bit::counter).length*(202000*S^5+2)+1
      change tailTime ≤ counter.length*(202000*S^5+2)+1 at tailBound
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
set_option maxHeartbeats 1000000
theorem range_all_fin (width : Nat) (predicate : Nat → Bool) :
    (List.range width).all predicate=(List.finRange width).all (fun i=>predicate i.val):=by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,List.mem_finRange,true_implies]
  constructor
  · intro all i;exact all i.val i.isLt
  · intro all i inside;exact all ⟨i,inside⟩
theorem rowSeen_iterate (width : Nat) (arcs : List Bool) (source : Fin width) :
    rowSeen width arcs source.val=RealizabilityVerifier.BitGraph.iterate width arcs source width:=by
  unfold rowSeen
  rw [reachInitialValues_initial width source]
  simpa only [RealizabilityVerifier.BitGraph.iterate,Nat.zero_add] using
    reachIterations_iterate width arcs source 0 width
theorem checkSource_eq (width : Nat) (arcs active : List Bool) (source : Fin width) :
    checkSource width arcs active source.val=
      (!RealizabilityVerifier.BitGraph.bitAt active source.val ||
        (List.finRange width).all (fun target=>!RealizabilityVerifier.BitGraph.bitAt active target.val ||
          RealizabilityVerifier.BitGraph.bitAt (RealizabilityVerifier.BitGraph.iterate width arcs source width) target.val)):=by
  rw [checkSource,rowSeen_iterate,implicationFold_all,Bool.true_and,range_all_fin]
theorem rowsFold_all (width : Nat) (arcs active : List Bool) (start count : Nat) (value : Bool) :
    rowsFold width arcs active start count value=
      (value && (List.range count).all (fun offset=>checkSource width arcs active (start+offset))):=by
  induction count generalizing start value with
  | zero=>simp [rowsFold]
  | succ count ih=>
    rw [rowsFold,ih]
    simp only [List.range_succ_eq_map,List.all_cons,List.all_map,Nat.add_zero,Bool.and_assoc]
    apply congrArg (fun bit=>value && (checkSource width arcs active start && bit))
    apply congrArg (fun f=>(List.range count).all f)
    funext i
    rw [show start+1+i=start+(i+1) by omega]
    rfl
theorem rowsFold_check (width : Nat) (arcs active : List Bool) (value : Bool) :
    rowsFold width arcs active 0 width value=(value && RealizabilityVerifier.BitGraph.check width arcs active):=by
  rw [rowsFold_all]
  simp only [Nat.zero_add]
  rw [range_all_fin]
  apply congrArg (fun bit=>value && bit)
  apply congrArg (fun f=>(List.finRange width).all f)
  funext source
  exact checkSource_eq width arcs active source
def reachCheckRoutine : Routine 22:=sequence (ofProgram (ListPrograms.copyProgram 21 2 23 12))
  (sequence (forEach 23 rowItem) (clear 17))
theorem reachCheck_executes (store : Store 22) (value : Bool) (tail : List Bool)
    (accumulated : store 19=value::tail) (empty : RowEmpty store) (e17 : store 17=[]) (e23 : store 23=[]) :
    ∃ time ≤ 7000000*((store 0).length+(store 18).length+(store 2).length+1)^6,
      Executes reachCheckRoutine store time (Function.update store 19
        ((value && RealizabilityVerifier.BitGraph.check (store 2).length (store 0) (store 18))::tail)):=by
  have copying:=copy_executes 21 2 23 12 (by decide) (by decide) (by decide) store
    (empty 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [e23,List.append_nil] at copying
  let prepared:=Function.update store 23 (store 2)
  obtain ⟨loopTime,loopBound,loopRun⟩:=rows_executes prepared (store 2) (by simp [prepared]) value tail
    (by simp [prepared,accumulated])
    (by intro r n0 n2 n17 n18 n19 n23;simp [prepared,n23,empty r n0 n2 n17 n18 n19 n23])
  let scanned:=rowsStore prepared (store 2).length value tail
  have cleaning:=clear_executes (17:Fin 24) scanned
  have indexAt : scanned 17=List.replicate (store 2).length true:=by
    simp [scanned,rowsStore,prepared,e17]
  rw [indexAt,List.length_replicate] at cleaning
  have final : Function.update scanned 17 []=Function.update store 19
      ((value && RealizabilityVerifier.BitGraph.check (store 2).length (store 0) (store 18))::tail):=by
    funext r
    by_cases n17 : r=17 <;> by_cases n19 : r=19 <;> by_cases n23 : r=23 <;>
      simp [scanned,rowsStore,prepared,e17,e23,n17,n19,n23,rowsFold_check]
  rw [final] at cleaning
  have loopLimit : loopTime ≤ (store 2).length*(202000*
      ((store 0).length+(store 18).length+2*(store 2).length+1)^5+2)+1:=by
    simpa [prepared,e17,Nat.two_mul,Nat.add_assoc] using loopBound
  let S:=(store 0).length+(store 18).length+(store 2).length+1
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have width : (store 2).length ≤ S:=by dsimp only [S];omega
  have base : (store 0).length+(store 18).length+2*(store 2).length+1 ≤ 2*S:=by dsimp only [S];omega
  have loopLimit' : loopTime ≤ 6464000*S^6+2*S+1:=by
    have b : loopTime ≤ S*(202000*(2*S)^5+2)+1:=by
      apply loopLimit.trans
      exact Nat.add_le_add_right (Nat.mul_le_mul width
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 5)) 2)) 1
    have expansion (x : Nat) : x*(202000*(2*x)^5+2)+1=6464000*x^6+2*x+1:=by ring
    exact expansion S ▸ b
  have linear : S ≤ S^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^6:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _ ≤ 7000000*S^6;dsimp only [S] at loopLimit' linear one ⊢;omega,
    copying.sequence (loopRun.sequence cleaning)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def graphFile (tables : Fin 8→List Bool) (width status arcs active : List Bool) : Store 40:=
  fun r=>if h : r.val<8 then tables ⟨r.val,h⟩ else if r=8 then width else if r=9 then status
    else if r=10 then arcs else if r=13 then active else []
def graphSize (tables : Fin 8→List Bool) (width : List Bool) : Nat:=
  (tables 0).length+(tables 1).length+(tables 2).length+(tables 3).length+
  (tables 4).length+(tables 5).length+(tables 6).length+(tables 7).length+width.length+1
def graphMatrixRoles : Fin 32 ↪ Fin 42:=⟨![0,1,2,3,4,5,6,7,12,14,15,16,
  17,18,19,20,21,22,23,24,25,26,27,28,29,11,30,31,32,8,10,33],by decide⟩
def graphActiveRoles : Fin 14 ↪ Fin 42:=⟨![0,1,2,12,8,13,14,15,16,11,17,18,19,20],by decide⟩
def graphReachRoles : Fin 24 ↪ Fin 42:=⟨![10,21,8,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,13,9,37,38,39,40],by decide⟩
def graphMatrixRoutine : Routine 40:=mapRegisters graphMatrixRoles arcMatrix
def graphActiveRoutine : Routine 40:=mapRegisters graphActiveRoles activeVector
def graphReachRoutine : Routine 40:=mapRegisters graphReachRoles reachCheckRoutine
theorem graphMatrix_executes (tables : Fin 8→List Bool) (width status : List Bool) :
    ∃ time ≤ 1000000*(graphSize tables width)^7,
      Executes graphMatrixRoutine (graphFile tables width status [] []) time
        (graphFile tables width status (arcTableValues tables width.length 0 0 width.length) []):=by
  let original:Store 30:=graphFile tables width status [] [] ∘ graphMatrixRoles
  have work : ArcWorkspaceEmpty original:=by
    intro r lo n25 n29
    fin_cases r <;> simp_all [original,graphFile,graphMatrixRoles]
  obtain ⟨time,bound,run⟩:=arcMatrix_executes original work
  have size : arcReadSize original+(original 29).length=graphSize tables width:=by
    simp [original,arcReadSize,graphSize,graphFile,graphMatrixRoles]
    omega
  rw [size] at bound
  have tableEq : arcTables original=tables:=by
    funext i
    fin_cases i <;> simp [arcTables,original,graphFile,graphMatrixRoles]
  have widthEq : original 29=width:=by simp [original,graphFile,graphMatrixRoles]
  rw [tableEq,widthEq] at run
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame arcMatrix graphMatrixRoles _ _ original _ time rfl _ _ run
  · intro r;fin_cases r <;> simp [original,graphFile,graphMatrixRoles]
  · intro r outside
    have n10 : r≠10:=by intro same;subst r;exact outside 30 rfl
    simp [graphFile,n10]
theorem graphActive_executes (tables : Fin 8→List Bool) (width status arcs : List Bool) :
    ∃ time ≤ 1000*(graphSize tables width)^2,
      Executes graphActiveRoutine (graphFile tables width status arcs []) time
        (graphFile tables width status arcs (activeValues (tables 0) (tables 1) (tables 2) 0 width.length)):=by
  let original:Store 12:=graphFile tables width status arcs [] ∘ graphActiveRoles
  obtain ⟨time,bound,run⟩:=activeVector_executes original
    (by simp [original,graphFile,graphActiveRoles]) (by simp [original,graphFile,graphActiveRoles])
    (by simp [original,graphFile,graphActiveRoles]) (by simp [original,graphFile,graphActiveRoles])
    (by simp [original,graphFile,graphActiveRoles]) (by simp [original,graphFile,graphActiveRoles])
    (by simp [original,graphFile,graphActiveRoles]) (by simp [original,graphFile,graphActiveRoles])
    (by simp [original,graphFile,graphActiveRoles])
  have originalSize : (original 0).length+(original 1).length+(original 2).length+(original 4).length+1≤
      graphSize tables width:=by simp [original,graphFile,graphActiveRoles,graphSize];omega
  refine ⟨time,bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left originalSize 2)),?_⟩
  apply relocate_executes_frame activeVector graphActiveRoles _ _ original _ time rfl _ _ run
  · intro r;fin_cases r <;> simp [original,graphFile,graphActiveRoles]
  · intro r outside
    have n13 : r≠13:=by intro same;subst r;exact outside 5 rfl
    simp [graphFile,n13]
theorem graphReach_executes (tables : Fin 8→List Bool) (width arcs active : List Bool)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 7000000*(arcs.length+active.length+width.length+1)^6,
      Executes graphReachRoutine (graphFile tables width (accepted::tail) arcs active) time
        (graphFile tables width ((accepted && RealizabilityVerifier.BitGraph.check width.length arcs active)::tail)
          arcs active):=by
  let original:Store 22:=graphFile tables width (accepted::tail) arcs active ∘ graphReachRoles
  have empty : RowEmpty original:=by
    intro r n0 n2 n17 n18 n19 n23
    fin_cases r <;> simp_all [original,graphFile,graphReachRoles]
  obtain ⟨time,bound,run⟩:=reachCheck_executes original accepted tail
    (by simp [original,graphFile,graphReachRoles]) empty
    (by simp [original,graphFile,graphReachRoles]) (by simp [original,graphFile,graphReachRoles])
  have normalized : (original 0).length+(original 18).length+(original 2).length+1=
      arcs.length+active.length+width.length+1:=by simp [original,graphFile,graphReachRoles]
  rw [normalized] at bound
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame reachCheckRoutine graphReachRoles _ _ original _ time rfl _ _ run
  · intro r;fin_cases r <;> simp [original,graphFile,graphReachRoles]
  · intro r outside
    have n9 : r≠9:=by intro same;subst r;exact outside 19 rfl
    simp [graphFile,n9]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def graphFieldsAnswer (tables : Fin 8→List Bool) (width : Nat) : Bool:=
  BitGraph.check width (arcTableValues tables width 0 0 width)
    (activeValues (tables 0) (tables 1) (tables 2) 0 width)
def graphCheckRoutine : Routine 40:=sequence graphMatrixRoutine
  (sequence graphActiveRoutine (sequence graphReachRoutine (sequence (clear 10) (clear 13))))
theorem graphCheck_executes (tables : Fin 8→List Bool) (width : List Bool) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 30000000000*(graphSize tables width)^12,
      Executes graphCheckRoutine (graphFile tables width (accepted::tail) [] []) time
        (graphFile tables width ((accepted && graphFieldsAnswer tables width.length)::tail) [] []):=by
  let arcs:=arcTableValues tables width.length 0 0 width.length
  let active:=activeValues (tables 0) (tables 1) (tables 2) 0 width.length
  obtain ⟨matrixTime,matrixBound,matrixRun⟩:=graphMatrix_executes tables width (accepted::tail)
  obtain ⟨activeTime,activeBound,activeRun⟩:=graphActive_executes tables width (accepted::tail) arcs
  obtain ⟨checkTime,checkBound,checkRun⟩:=graphReach_executes tables width arcs active accepted tail
  let answer:=accepted && graphFieldsAnswer tables width.length
  let checked:=graphFile tables width (answer::tail) arcs active
  have clearArcs:=clear_executes (10:Fin 42) checked
  have arcsAt : checked 10=arcs:=by simp [checked,graphFile]
  rw [arcsAt] at clearArcs
  have clearArcsStore : Function.update checked 10 []=graphFile tables width (answer::tail) [] active:=by
    funext r
    by_cases same : r=10
    · subst r;simp [graphFile]
    · simp [checked,graphFile,same]
  rw [clearArcsStore] at clearArcs
  let halfway:=graphFile tables width (answer::tail) [] active
  have clearActive:=clear_executes (13:Fin 42) halfway
  have activeAt : halfway 13=active:=by simp [halfway,graphFile]
  rw [activeAt] at clearActive
  have final : Function.update halfway 13 []=graphFile tables width (answer::tail) [] []:=by
    funext r
    by_cases same : r=13
    · subst r;simp [graphFile]
    · simp [halfway,graphFile,same]
  rw [final] at clearActive
  have arcLength : arcs.length=width.length*width.length:=arcTableValues_length _ _ _ _ _
  have activeLength : active.length=width.length:=activeValues_length _ _ _ _ _
  rw [arcLength,activeLength] at checkBound
  rw [arcLength] at clearArcs
  rw [activeLength] at clearActive
  let S:=graphSize tables width
  have positive : 1≤ S:=by dsimp only [S,graphSize];omega
  have widthBound : width.length≤ S:=by dsimp only [S,graphSize];omega
  have squareWidth : width.length*width.length≤ S^2:=by
    calc _≤ S*S:=Nat.mul_le_mul widthBound widthBound
         _=S^2:=(pow_two S).symm
  have base : width.length*width.length+width.length+width.length+1≤4*S^2:=by
    have linear : S≤ S^2:=Nat.le_self_pow (by decide) _
    have one : 1≤ S^2:=Nat.one_le_pow _ _ positive
    omega
  have checkLimit : checkTime≤28672000000*S^12:=by
    have bound : checkTime≤7000000*(4*S^2)^6:=checkBound.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 6))
    have expansion (x : Nat) : 7000000*(4*x^2)^6=28672000000*x^12:=by ring
    exact expansion S ▸ bound
  have matrixLimit : matrixTime≤1000000*S^12:=matrixBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by decide)))
  have activeLimit : activeTime≤1000*S^12:=activeBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by decide)))
  have square : width.length*width.length≤ S^12:=squareWidth.trans (Nat.pow_le_pow_right positive (by decide))
  have linear : width.length≤ S^12:=widthBound.trans (Nat.le_self_pow (by decide) _)
  have one : 1≤ S^12:=Nat.one_le_pow _ _ positive
  have execution:=matrixRun.sequence (activeRun.sequence (checkRun.sequence (clearArcs.sequence clearActive)))
  exact ⟨_,by change _≤30000000000*S^12;omega,execution⟩
theorem graphFieldsAnswer_fields (tables : Fin 8→List Bool) (width : Nat) :
    graphFieldsAnswer tables width=
      BitGraph.check width
        (CompactGraph.matrixBits (CompactGraph.fieldsArc (CompactGraph.fieldsFromBits width
          (tables 0) (tables 1) (tables 2) (tables 3) (tables 4) (tables 5) (tables 6) (tables 7))))
        (CompactGraph.vectorBits (CompactGraph.fieldsActive (CompactGraph.fieldsFromBits width
          (tables 0) (tables 1) (tables 2) (tables 3) (tables 4) (tables 5) (tables 6) (tables 7)))):=by
  unfold graphFieldsAnswer
  rw [arcTableValues_fields,activeValues_fields width (tables 0) (tables 1) (tables 2)
    (tables 3) (tables 4) (tables 5) (tables 6) (tables 7)]
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier
def graphTablesOfFields {size : Nat} (fields : CompactGraph.Fields size) : Fin 8→List Bool:=![
  CompactGraph.vectorBits fields.isNew,CompactGraph.vectorBits fields.isOld,
  CompactGraph.vectorBits fields.isOutside,CompactGraph.vectorBits fields.degreePositive,
  CompactGraph.vectorBits fields.leavingPositive,CompactGraph.vectorBits fields.deficitPositive,
  CompactGraph.matrixBits fields.parentMatches,CompactGraph.matrixBits fields.incomingPositive]
theorem graphSize_tabulated {size : Nat} (fields : CompactGraph.Fields size) (width : List Bool) :
    graphSize (graphTablesOfFields fields) width=6*size+2*size*size+width.length+1:=by
  simp [graphSize,graphTablesOfFields]
  ring
theorem graphFieldsAnswer_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (round : Nat) :
    graphFieldsAnswer (graphTablesOfFields (CompactGraph.actualFields N vista weights round))
      (vista.nodes.size+1)=connectedCheck (roundArc N vista weights round):=by
  rw [graphFieldsAnswer_fields]
  have fieldsEq : CompactGraph.fieldsFromBits (vista.nodes.size+1)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 0)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 1)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 2)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 3)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 4)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 5)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 6)
      (graphTablesOfFields (CompactGraph.actualFields N vista weights round) 7)=
        CompactGraph.actualFields N vista weights round:=
    CompactGraph.fieldsFromBits_tabulated _
  rw [fieldsEq]
  exact CompactGraph.tabulated_check_eq N vista weights round
theorem graphCheck_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (round : Nat)
    (width : List Bool) (dimension : width.length=vista.nodes.size+1)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 30000000000*(graphSize (graphTablesOfFields (CompactGraph.actualFields N vista weights round)) width)^12,
      Executes graphCheckRoutine
        (graphFile (graphTablesOfFields (CompactGraph.actualFields N vista weights round)) width (accepted::tail) [] []) time
        (graphFile (graphTablesOfFields (CompactGraph.actualFields N vista weights round)) width
          ((accepted && connectedCheck (roundArc N vista weights round))::tail) [] []):=by
  obtain ⟨time,bound,run⟩:=graphCheck_executes (graphTablesOfFields (CompactGraph.actualFields N vista weights round))
    width accepted tail
  rw [dimension,graphFieldsAnswer_actual] at run
  exact ⟨time,bound,run⟩
end Counting.StackMachine.RealizabilityCheck
end


