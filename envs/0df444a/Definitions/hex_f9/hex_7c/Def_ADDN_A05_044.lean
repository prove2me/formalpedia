-- Prove2me | Definitions.hex_f9.hex_7c.Def_ADDN_A05_044
-- name    : ADDN_A05_044
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:46:01.551075+00:00
-- url     : https://prove2.me/theorems/f97c70b3-082c-5600-8a87-d42140bbe1d2
-- title:
--   ADDN library part A05_044
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagCompare`, `Counting.StackDagComparePreserving`, `Counting.StackDagSortBank`, `Counting.StackDagSortReadCompare`, `Counting.StackRealizabilityArcRow`, `Counting.StackRealizabilityArcRows`, `Counting.StackRealizabilityReachLoop`, `Counting.StackRealizabilityReachSpec`, `Counting.StackRealizabilityReachLift` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A04_011`, `Definitions.Def_ADDN_A04_036`, `Definitions.Def_ADDN_A04_041`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_3f.hex_4b.Def_ADDN_A04_011
import Definitions.hex_41.hex_e6.Def_ADDN_A04_036
import Definitions.hex_d1.hex_25.Def_ADDN_A04_041

section
namespace Counting.StackMachine.DagUpdate.Key
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def compareNodes : Routine 62 := sequence prepareKeys compareKeys
def nodesComparisonResult (store : Store 62) (left right : Executable.Node) : Store 62 :=
  Function.update (Function.update (Function.update store 0 []) 1 [])
    2 [Executable.lexLE left.key right.key]
theorem compareNodes_executes (store : Store 62) (left right : Executable.Node)
    (leftAt : store 0=Encoding.node.encode left) (rightAt : store 1=Encoding.node.encode right)
    (empty : ∀ r : Fin 64,(2≤ r.val ∧ r.val≤13) ∨ (40≤ r.val ∧ r.val≤44) ∨
      (49≤ r.val ∧ r.val≤51) → store r=[]) :
    ∃ time≤10000*((store 0).length+(store 1).length+1)^2,
      Executes compareNodes store time (nodesComparisonResult store left right) := by
  have prepared := prepareKeys_executes store left right leftAt rightAt (by
    intro r allowed
    apply empty r
    rcases allowed with h|h|h
    · subst r;decide
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h))
  obtain ⟨time,bounded,compared⟩ := compareKeys_executes (preparedKeys store left right) left.key right.key
    (by simp [preparedKeys]) (by simp [preparedKeys]) (by
      intro r allowed
      fin_cases r <;> simp_all [preparedKeys])
  have final : Function.update (Function.update (Function.update (preparedKeys store left right) 50 []) 51 [])
      2 [Executable.lexLE left.key right.key]=nodesComparisonResult store left right := by
    funext r
    fin_cases r <;> simp [preparedKeys,nodesComparisonResult,empty]
  rw [final] at compared
  refine ⟨prepareKeysCost left right+1+time,?_,prepared.sequence compared⟩
  have costLeft := keyBudget_linear left
  have costRight := keyBudget_linear right
  have sizeLeft := Executable.sequence_key_length left
  have sizeRight := Executable.sequence_key_length right
  have sizes : (Encoding.sequence Encoding.natural left.key).length+
      (Encoding.sequence Encoding.natural right.key).length+1≤
      5*((Encoding.node.encode left).length+(Encoding.node.encode right).length+1) := by omega
  have squares : ((Encoding.sequence Encoding.natural left.key).length+
      (Encoding.sequence Encoding.natural right.key).length+1)^2≤
      (5*((Encoding.node.encode left).length+(Encoding.node.encode right).length+1))^2 := by
    gcongr
  simp only [preparedKeys,Function.update_self,Function.update_of_ne (show (50:Fin 64)≠51 by decide)] at bounded
  rw [leftAt,rightAt]
  unfold prepareKeysCost
  nlinarith
end Counting.StackMachine.DagUpdate.Key
end
section
namespace Counting.StackMachine.DagUpdate.Key
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def wideComparisonRoles : Fin 64 ↪ Fin 72 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r : Fin 72=>r.val) equal)⟩
def compareWide : Routine 70 := relocate compareNodes wideComparisonRoles
private theorem compareWide_executes (store : Store 70) (left right : Executable.Node)
    (leftAt : store 0=Encoding.node.encode left) (rightAt : store 1=Encoding.node.encode right)
    (empty : ∀ r : Fin 72,(2≤ r.val ∧ r.val≤13) ∨ (40≤ r.val ∧ r.val≤44) ∨
      (49≤ r.val ∧ r.val≤51) → store r=[]) :
    ∃ time≤10000*((store 0).length+(store 1).length+1)^2,
      Executes compareWide store time
        (Function.update (Function.update (Function.update store 0 []) 1 [])
          2 [Executable.lexLE left.key right.key]) := by
  let localStore : Store 62 := store ∘ wideComparisonRoles
  obtain ⟨time,bounded,run⟩ := compareNodes_executes localStore left right leftAt rightAt (by
    intro r allowed
    exact empty (wideComparisonRoles r) allowed)
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame compareNodes wideComparisonRoles store _ localStore
    (nodesComparisonResult localStore left right) time rfl _ _ run
  · intro r
    fin_cases r <;> simp [wideComparisonRoles,nodesComparisonResult,localStore]
  · intro r outside
    have n0 : r≠0 := fun same=>outside 0 (by simpa [wideComparisonRoles] using same.symm)
    have n1 : r≠1 := fun same=>outside 1 (by simpa [wideComparisonRoles] using same.symm)
    have n2 : r≠2 := fun same=>outside 2 (by simpa [wideComparisonRoles] using same.symm)
    simp [n0,n1,n2]
def preservingNodes : Routine 70 := sequence (ofProgram (ListPrograms.copyProgram 69 64 0 67))
  (sequence (ofProgram (ListPrograms.copyProgram 69 65 1 67))
    (sequence compareWide (move 69 2 66 67)))
theorem preservingNodes_executes (store : Store 70) (left right : Executable.Node)
    (leftAt : store 64=Encoding.node.encode left) (rightAt : store 65=Encoding.node.encode right)
    (empty : ∀ r : Fin 72,r.val≤13 ∨ (40≤ r.val ∧ r.val≤44) ∨
      (49≤ r.val ∧ r.val≤51) ∨ r=67 → store r=[]) :
    ∃ time≤11000*((store 64).length+(store 65).length+1)^2,
      Executes preservingNodes store time
        (Function.update store 66 (Executable.lexLE left.key right.key::store 66)) := by
  have first := copy_executes 69 (64:Fin 72) 0 67 (by decide) (by decide) (by decide)
    store (empty 67 (by simp))
  rw [empty 0 (by simp),List.append_nil] at first
  let s1 := Function.update store 0 (store 64)
  have second := copy_executes 69 (65:Fin 72) 1 67 (by decide) (by decide) (by decide)
    s1 (by simp [s1,empty])
  have source : s1 65=store 65 := by simp [s1]
  have target : s1 1=[] := by simp [s1,empty]
  rw [source,target,List.append_nil] at second
  let s2 := Function.update s1 1 (store 65)
  obtain ⟨time,bounded,compared⟩ := compareWide_executes s2 left right
    (by simp [s2,s1,leftAt]) (by simp [s2,rightAt]) (by
      intro r allowed
      fin_cases r <;> simp_all [s2,s1])
  let s3 := Function.update (Function.update (Function.update s2 0 []) 1 [])
    2 [Executable.lexLE left.key right.key]
  have moving := move_executes 69 (2:Fin 72) 66 67 (by decide) (by decide) (by decide)
    s3 (by simp [s3,s2,s1,empty])
  have flag : s3 2=[Executable.lexLE left.key right.key] := by simp [s3]
  have tail : s3 66=store 66 := by simp [s3,s2,s1]
  rw [flag,tail,List.length_singleton,List.singleton_append] at moving
  have final : Function.update (Function.update s3 66 (Executable.lexLE left.key right.key::store 66)) 2 []=
      Function.update store 66 (Executable.lexLE left.key right.key::store 66) := by
    funext r
    fin_cases r <;> simp [s3,s2,s1,empty]
  rw [final] at moving
  refine ⟨_,?_,first.sequence (second.sequence (compared.sequence moving))⟩
  simp only [s2,s1,Function.update_self,Function.update_of_ne (show (0:Fin 72)≠1 by decide)] at bounded
  nlinarith
end Counting.StackMachine.DagUpdate.Key
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def recordRoles : Fin 20 ↪ Fin 96 := ⟨![80,81,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,65,78,79],by decide⟩
def readSortedRecord : Routine 94 := relocate readRecord recordRoles
def comparisonRoles : Fin 72 ↪ Fin 96 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r : Fin 96=>r.val) equal)⟩
def compareSortedNodes : Routine 94 := relocate Key.preservingNodes comparisonRoles
theorem readSortedRecord_executes (store : Store 94) (record : Record) (suffix : List Bool)
    (source : store 80=recordCodec.encode record++suffix) (status : store 81=[true])
    (outputEmpty : store 65=[]) (empty : ∀ r : Fin 96,r.val≤14 → store r=[]) :
    ∃ time≤2100*((store 80).length+1)^3,
      Executes readSortedRecord store time
        (Function.update (Function.update store 80 suffix) 65 (recordCodec.encode record)) := by
  let localStore : Store 18 := store ∘ recordRoles
  obtain ⟨time,bounded,run⟩ := readRecord_executes localStore record suffix true [] source status (by
    intro r lower upper
    fin_cases r <;> simp_all [localStore,recordRoles])
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame readRecord recordRoles store _ localStore
    (Function.update (Function.update localStore 0 suffix) 17 (recordCodec.encode record)) time rfl _ _ run
  · intro r
    fin_cases r <;> simp [recordRoles,localStore]
  · intro r outside
    have n80 : r≠80 := fun same=>outside 0 (by simpa [recordRoles] using same.symm)
    have n65 : r≠65 := fun same=>outside 17 (by simpa [recordRoles] using same.symm)
    simp [n80,n65]
theorem compareSortedNodes_executes (store : Store 94) (left right : Executable.Node)
    (leftAt : store 64=Encoding.node.encode left) (rightAt : store 65=Encoding.node.encode right)
    (empty : ∀ r : Fin 96,r.val≤13 ∨ (40≤ r.val ∧ r.val≤44) ∨
      (49≤ r.val ∧ r.val≤51) ∨ r=67 → store r=[]) :
    ∃ time≤11000*((store 64).length+(store 65).length+1)^2,
      Executes compareSortedNodes store time
        (Function.update store 66 (Executable.lexLE left.key right.key::store 66)) := by
  let localStore : Store 70 := store ∘ comparisonRoles
  obtain ⟨time,bounded,run⟩ := Key.preservingNodes_executes localStore left right leftAt rightAt (by
    intro r allowed
    apply empty (comparisonRoles r)
    simpa [comparisonRoles,Fin.ext_iff] using allowed)
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Key.preservingNodes comparisonRoles store _ localStore
    (Function.update localStore 66 (Executable.lexLE left.key right.key::localStore 66)) time rfl _ _ run
  · intro r
    fin_cases r <;> simp [comparisonRoles,localStore]
  · intro r outside
    have n66 : r≠66 := fun same=>outside 66 (by simpa [comparisonRoles] using same.symm)
    simp [n66]
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def readCompare : Routine 94 := sequence readSortedRecord
  (sequence (ofProgram (unframeProgram 93 65 88 89)) compareSortedNodes)
def comparedRecord (store : Store 94) (query : Executable.Node) (record : Record) (suffix : List Bool) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update store 80 suffix)
    65 (Encoding.node.encode record.2)) 88 record.1.bits)
    66 [Executable.lexLE query.key record.2.key]
theorem readCompare_executes (store : Store 94) (query : Executable.Node) (record : Record) (suffix : List Bool)
    (source : store 80=recordCodec.encode record++suffix)
    (queryAt : store 64=Encoding.node.encode query) (status : store 81=[true])
    (empty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
      r=65 ∨ r=66 ∨ r=67 ∨ r=88 ∨ r=89 → store r=[]) :
    ∃ time≤14000*((store 80).length+(store 64).length+1)^3,
      Executes readCompare store time (comparedRecord store query record suffix) := by
  obtain ⟨readTime,readBound,reading⟩ := readSortedRecord_executes store record suffix source status
    (empty 65 (by simp)) (fun r lower=>empty r (Or.inl lower))
  let read := Function.update (Function.update store 80 suffix) 65 (recordCodec.encode record)
  have split := unframe_canonical_executes 93 (65:Fin 96) 88 89 (by decide) (by decide) (by decide)
    read record.1.bits (Encoding.node.encode record.2)
    (by simp [read,recordCodec,Encoding.product,Encoding.natural]) (by simp [read,empty])
  have indexEmpty : read 88=[] := by simp [read,empty]
  rw [indexEmpty,List.append_nil] at split
  let separated := Function.update (Function.update read 65 (Encoding.node.encode record.2)) 88 record.1.bits
  obtain ⟨compareTime,compareBound,compared⟩ := compareSortedNodes_executes separated query record.2
    (by simp [separated,read,queryAt]) (by simp [separated]) (by
      intro r allowed
      fin_cases r <;> simp_all [separated,read])
  have flagEmpty : separated 66=[] := by simp [separated,read,empty]
  rw [flagEmpty] at compared
  have final : Function.update separated 66 [Executable.lexLE query.key record.2.key]=
      comparedRecord store query record suffix := by
    simp only [separated,read,Function.update_idem,comparedRecord]
  rw [final] at compared
  refine ⟨readTime+1+((5*record.1.bits.length+2)+1+compareTime),?_,reading.sequence (split.sequence compared)⟩
  have nodeSize : (Encoding.node.encode record.2).length≤(store 80).length := by
    rw [source]
    simp only [recordCodec,Encoding.product,List.length_append]
    omega
  have indexSize : record.1.bits.length≤(store 80).length := by
    rw [source]
    simp only [recordCodec,Encoding.product,List.length_append,Encoding.natural_length,Encoding.bits_length]
    omega
  have querySize : separated 64=store 64 := by simp [separated,read]
  have currentSize : separated 65=Encoding.node.encode record.2 := by simp [separated]
  rw [querySize,currentSize] at compareBound
  let K := (store 80).length+(store 64).length+1
  have one : 1≤ K := by omega
  have readPower : ((store 80).length+1)^3≤ K^3 := by gcongr;omega
  have comparePower : ((store 64).length+(Encoding.node.encode record.2).length+1)^2≤ K^3 := by
    calc
      _≤ K^2 := by gcongr;omega
      _≤ K^3 := Nat.pow_le_pow_right one (by decide)
  have linear : K≤ K^3 := Nat.le_self_pow (by decide) _
  change _≤14000*K^3
  have indexK : record.1.bits.length≤ K := by omega
  have onePower : 1≤ K^3 := one_le_pow₀ one
  have readFinal := readBound.trans (Nat.mul_le_mul_left 2100 readPower)
  have compareFinal := compareBound.trans (Nat.mul_le_mul_left 11000 comparePower)
  omega
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def arcRow : Routine 30:=sequence (ofProgram (ListPrograms.copyProgram 29 8 11 26))
  (sequence (ofProgram (ListPrograms.copyProgram 29 29 30 26))
    (sequence (forEach 30 arcItem) (sequence (clear 9) (sequence (clear 11) (pushBit 8 true)))))
def arcRowStore (store : Store 30) : Store 30:=
  Function.update (Function.update (Function.update store
    24 ((arcRowValues (arcTables store) (store 29).length (store 8).length 0
      (store 10).length (store 8).length (store 29).length).reverse++store 24))
    10 (List.replicate (store 29).length true++store 10))
    8 (true::store 8)
theorem arcRow_executes (store : Store 30)
    (flags : ∀r : Fin 32,12≤ r.val → r.val<24 → store r=[])
    (e9 : store 9=[]) (e11 : store 11=[]) (e30 : store 30=[])
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 10000*(arcReadSize store+(store 29).length)^3,
      Executes arcRow store time (arcRowStore store):=by
  have copyIndex:=copy_executes 29 8 11 26 (by decide) (by decide) (by decide) store e26
  rw [e11,List.append_nil] at copyIndex
  let indexed:=Function.update store 11 (store 8)
  have copyWidth:=copy_executes 29 29 30 26 (by decide) (by decide) (by decide) indexed
    (by simp [indexed,e26])
  have atWidth : indexed 29=store 29:=by simp [indexed]
  have atCounter : indexed 30=[]:=by simp [indexed,e30]
  rw [atWidth,atCounter,List.append_nil] at copyWidth
  let prepared:=Function.update indexed 30 (store 29)
  have preparedFlags (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : prepared r=[]:=by
    have n11 : r≠11:=by intro same;subst r;simp at lo
    have n30 : r≠30:=by intro same;subst r;simp at hi
    simp [prepared,indexed,n11,n30,flags r lo hi]
  obtain ⟨loopTime,loopBound,loopRun⟩:=arcLoop_executes prepared (store 29) (by simp [prepared]) preparedFlags
    (by simp [prepared,indexed,e26]) (by simp [prepared,indexed,e27]) (by simp [prepared,indexed,e28])
  let scanned:=arcLoopStore prepared (store 29)
  have clearY:=clear_executes (9:Fin 32) scanned
  have atY : scanned 9=List.replicate (store 29).length true:=by
    simp [scanned,arcLoopStore,prepared,indexed,e9]
  rw [atY,List.length_replicate] at clearY
  let clearedY:=Function.update scanned 9 []
  have clearYX:=clear_executes (11:Fin 32) clearedY
  have atYX : clearedY 11=(List.replicate (store 29).length (store 29)).flatten++store 8:=by
    simp [clearedY,scanned,arcLoopStore,prepared,indexed]
  rw [atYX,List.length_append,List.length_flatten,List.map_replicate,List.sum_replicate,smul_eq_mul] at clearYX
  let cleared:=Function.update clearedY 11 []
  have nextX:=pushBit_executes (8:Fin 32) true cleared
  have atX : cleared 8=store 8:=by simp [cleared,clearedY,scanned,arcLoopStore,prepared,indexed]
  rw [atX] at nextX
  have final : Function.update cleared 8 (true::store 8)=arcRowStore store:=by
    funext r
    fin_cases r <;> simp [cleared,clearedY,scanned,arcLoopStore,prepared,indexed,arcRowStore,
      e9,e11,e30]
  rw [final] at nextX
  have prepSize : arcReadSize prepared=arcReadSize store+(store 8).length:=by
    simp [arcReadSize,prepared,indexed,e11]
    omega
  have prepWidth : prepared 29=store 29:=by simp [prepared,indexed]
  rw [prepSize,prepWidth] at loopBound
  let S:=arcReadSize store+(store 29).length
  have positive : 1≤ S:=by dsimp only [S,arcReadSize];omega
  have width : (store 29).length≤ S:=by dsimp only [S];omega
  have xBound : (store 8).length≤ S:=by dsimp only [S,arcReadSize];omega
  have baseBound : arcReadSize store+(store 8).length+(store 29).length+
      (store 29).length*((store 29).length+2)≤5*S^2:=by
    have product:=Nat.mul_le_mul width (show (store 29).length+2≤3*S by omega)
    have linear : S≤ S^2:=Nat.le_self_pow (by decide) _
    have reassoc : arcReadSize store+(store 8).length+(store 29).length=S+(store 8).length:=by
      dsimp only [S];omega
    rw [reassoc]
    nlinarith only [product,linear,xBound]
  have loopLimit : loopTime≤5500*S^3+2*S+1:=by
    have bound : loopTime≤ S*(1100*(5*S^2)+2)+1:=loopBound.trans
      (Nat.add_le_add_right (Nat.mul_le_mul width (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ baseBound) 2)) 1)
    have expansion (x : Nat) : x*(1100*(5*x^2)+2)+1=5500*x^3+2*x+1:=by ring
    exact expansion S ▸ bound
  have square : (store 29).length*(store 29).length≤ S^3:=by
    calc
      _≤ S*S:=Nat.mul_le_mul width width
      _=S^2:=(pow_two S).symm
      _≤ S^3:=Nat.pow_le_pow_right positive (by decide)
  have linear : S≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^3:=Nat.one_le_pow _ _ positive
  have execution:=copyIndex.sequence (copyWidth.sequence (loopRun.sequence (clearY.sequence (clearYX.sequence nextX))))
  exact ⟨_,by change _≤10000*S^3;dsimp only [S] at loopLimit square linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def arcRowsStore (store : Store 30) (bits : List Bool) : Store 30:=
  Function.update (Function.update (Function.update (Function.update store 31 [])
    24 ((arcTableValues (arcTables store) (store 29).length (store 8).length
      (store 10).length bits.length).reverse++store 24))
    8 (List.replicate bits.length true++store 8))
    10 ((List.replicate bits.length (List.replicate (store 29).length true)).flatten++store 10)
theorem arcRows_executes (store : Store 30) (bits : List Bool) (counted : store 31=bits)
    (flags : ∀r : Fin 32,12≤ r.val → r.val<24 → store r=[])
    (e9 : store 9=[]) (e11 : store 11=[]) (e30 : store 30=[])
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ bits.length*(10000*(arcReadSize store+(store 29).length+
        bits.length*((store 29).length+1))^3+2)+1,
      Executes (forEach 31 arcRow) store time (arcRowsStore store bits):=by
  induction bits generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (31:Fin 32) arcRow store counted
    have final : arcRowsStore store []=store:=by
      funext r
      by_cases r8 : r=8 <;> by_cases r10 : r=10 <;> by_cases r24 : r=24 <;> by_cases r31 : r=31 <;>
        simp [arcRowsStore,arcTableValues,r8,r10,r24,r31,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 31 bits
    have consumedFlags (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : consumed r=[]:=by
      have ne : r≠31:=by intro same;subst r;simp at hi
      simp [consumed,Function.update_of_ne ne,flags r lo hi]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=arcRow_executes consumed consumedFlags
      (by simp [consumed,e9]) (by simp [consumed,e11]) (by simp [consumed,e30])
      (by simp [consumed,e26]) (by simp [consumed,e27]) (by simp [consumed,e28])
    let middle:=arcRowStore consumed
    have middleFlags (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : middle r=[]:=by
      have n8 : r≠8:=by intro same;subst r;simp at lo
      have n10 : r≠10:=by intro same;subst r;simp at lo
      have n24 : r≠24:=by intro same;subst r;simp at hi
      simp [middle,arcRowStore,n8,n10,n24,consumedFlags r lo hi]
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,arcRowStore,consumed]) middleFlags
      (by simp [middle,arcRowStore,consumed,e9]) (by simp [middle,arcRowStore,consumed,e11])
      (by simp [middle,arcRowStore,consumed,e30]) (by simp [middle,arcRowStore,consumed,e26])
      (by simp [middle,arcRowStore,consumed,e27]) (by simp [middle,arcRowStore,consumed,e28])
    have firstRun:=repeat_iteration (31:Fin 32) arcRow store bit bits counted bodyTime finishBody bodyRun bodyHalted
    have final : arcRowsStore middle bits=arcRowsStore store (bit::bits):=by
      funext r
      by_cases r8 : r=8 <;> by_cases r10 : r=10 <;> by_cases r24 : r=24 <;> by_cases r31 : r=31 <;>
        simp [arcRowsStore,middle,arcRowStore,consumed,arcTableValues,
          r8,r10,r24,r31,List.replicate_succ',List.flatten_append,List.append_assoc,Nat.add_comm]
      all_goals simp only [←List.append_assoc,←List.replicate_add,Nat.add_comm]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have bodySize : arcReadSize consumed+(consumed 29).length=arcReadSize store+(store 29).length:=by
        simp [arcReadSize,consumed]
      rw [bodySize] at bodyBound
      have tailSize : arcReadSize middle+(middle 29).length+bits.length*((middle 29).length+1)=
          arcReadSize store+(store 29).length+(bit::bits).length*((store 29).length+1):=by
        simp [arcReadSize,middle,arcRowStore,consumed,List.length_cons,List.length_append,Nat.add_mul]
        omega
      rw [tailSize] at tailBound
      let S:=arcReadSize store+(store 29).length+(bit::bits).length*((store 29).length+1)
      have bodyLimit : bodyTime≤10000*S^3:=by
        apply bodyBound.trans
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
      change bodyTime+2+tailTime≤(bit::bits).length*(10000*S^3+2)+1
      change tailTime≤ bits.length*(10000*S^3+2)+1 at tailBound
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
set_option maxHeartbeats 800000
def reachFold (arcs seen : List Bool) (width : Nat) : Nat → Nat → Nat → Bool → Bool
  | _,_,0,value=>value
  | source,arc,count+1,value=>reachFold arcs seen width (source+1) (arc+width) count
      (value || (RealizabilityVerifier.BitGraph.bitAt seen source && RealizabilityVerifier.BitGraph.bitAt arcs arc))
def reachLoopStore (store : Store 12) (value : Bool) (tail bits : List Bool) : Store 12:=
  Function.update (Function.update (Function.update (Function.update store 13 [])
    5 (reachFold (store 0) (store 1) (store 2).length (store 3).length (store 4).length bits.length value::tail))
    3 (List.replicate bits.length true++store 3))
    4 ((List.replicate bits.length (store 2)).flatten++store 4)
theorem reachLoop_executes (store : Store 12) (value : Bool) (tail bits : List Bool)
    (accumulated : store 5=value::tail) (counted : store 13=bits)
    (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) :
    ∃ time ≤ bits.length*(60*((store 0).length+(store 1).length+(store 2).length+
        (store 3).length+(store 4).length+1+bits.length*((store 2).length+1))+2)+1,
      Executes (forEach 13 reachItem) store time (reachLoopStore store value tail bits):=by
  induction bits generalizing store value with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (13:Fin 14) reachItem store counted
    have final : reachLoopStore store value tail []=store:=by
      funext r
      by_cases r3 : r=3 <;> by_cases r4 : r=4 <;> by_cases r5 : r=5 <;> by_cases r13 : r=13 <;>
        simp [reachLoopStore,reachFold,r3,r4,r5,r13,counted,accumulated]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 13 bits
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=reachItem_executes consumed value tail
      (by simp [consumed,accumulated]) (by simp [consumed,e6]) (by simp [consumed,e7])
      (by simp [consumed,e9]) (by simp [consumed,e10]) (by simp [consumed,e11]) (by simp [consumed,e12])
    let nextValue:=value || reachContribution store
    let middle:=reachItemStore consumed value tail
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle nextValue
      (by simp [middle,reachItemStore,nextValue,reachContribution,consumed])
      (by simp [middle,reachItemStore,consumed])
      (by simp [middle,reachItemStore,consumed,e6]) (by simp [middle,reachItemStore,consumed,e7])
      (by simp [middle,reachItemStore,consumed,e9]) (by simp [middle,reachItemStore,consumed,e10])
      (by simp [middle,reachItemStore,consumed,e11]) (by simp [middle,reachItemStore,consumed,e12])
    have firstRun:=repeat_iteration (13:Fin 14) reachItem store bit bits counted bodyTime finishBody bodyRun bodyHalted
    have final : reachLoopStore middle nextValue tail bits=reachLoopStore store value tail (bit::bits):=by
      funext r
      by_cases r3 : r=3 <;> by_cases r4 : r=4 <;> by_cases r5 : r=5 <;> by_cases r13 : r=13 <;>
        simp [reachLoopStore,middle,reachItemStore,consumed,reachFold,nextValue,reachContribution,
          r3,r4,r5,r13,List.replicate_succ',List.flatten_append,List.append_assoc,Nat.add_comm]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · simp only [consumed,Function.update_of_ne (by decide : (0:Fin 14)≠13),
        Function.update_of_ne (by decide : (1:Fin 14)≠13),Function.update_of_ne (by decide : (2:Fin 14)≠13),
        Function.update_of_ne (by decide : (3:Fin 14)≠13),Function.update_of_ne (by decide : (4:Fin 14)≠13)] at bodyBound
      have tailSize : (middle 0).length+(middle 1).length+(middle 2).length+
          (middle 3).length+(middle 4).length+1+bits.length*((middle 2).length+1)=
          (store 0).length+(store 1).length+(store 2).length+(store 3).length+(store 4).length+1+
            (bit::bits).length*((store 2).length+1):=by
        simp [middle,reachItemStore,consumed,List.length_cons,List.length_append,Nat.add_mul]
        omega
      rw [tailSize] at tailBound
      let bound:=(store 0).length+(store 1).length+(store 2).length+(store 3).length+(store 4).length+1+
        (bit::bits).length*((store 2).length+1)
      have bodyLimit : bodyTime ≤ 60*bound:=by apply bodyBound.trans;dsimp only [bound];omega
      change bodyTime+2+tailTime ≤ (bit::bits).length*(60*bound+2)+1
      change tailTime ≤ bits.length*(60*bound+2)+1 at tailBound
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem reachFold_eq_any (arcs seen : List Bool) (width source arc count : Nat) (value : Bool) :
    reachFold arcs seen width source arc count value=
      (value || (List.range count).any (fun offset=>
        RealizabilityVerifier.BitGraph.bitAt seen (source+offset) &&
          RealizabilityVerifier.BitGraph.bitAt arcs (arc+offset*width))):=by
  induction count generalizing source arc value with
  | zero=>simp [reachFold]
  | succ count ih=>
    rw [reachFold,ih]
    simp only [List.range_succ_eq_map,List.any_cons,List.any_map,Nat.add_zero,Nat.zero_mul,
      Bool.or_assoc]
    apply congrArg (fun bit=>value || ((RealizabilityVerifier.BitGraph.bitAt seen source &&
      RealizabilityVerifier.BitGraph.bitAt arcs arc)||bit))
    apply congrArg (fun f=> (List.range count).any f)
    funext offset
    rw [show source+1+offset=source+(offset+1) by omega,
      show arc+width+offset*width=arc+(offset+1)*width by ring]
    rfl
theorem reachFold_target (size : Nat) (arcs seen : List Bool) (target : Fin size) :
    reachFold arcs seen size 0 target.val size (RealizabilityVerifier.BitGraph.bitAt seen target.val)=
      RealizabilityVerifier.BitGraph.bitAt (RealizabilityVerifier.BitGraph.reachPass size arcs seen) target.val:=by
  rw [reachFold_eq_any,RealizabilityVerifier.BitGraph.reachPass_at]
  apply congrArg (fun bit=>RealizabilityVerifier.BitGraph.bitAt seen target.val || bit)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,List.mem_finRange,true_and,Nat.zero_add]
  constructor
  · rintro ⟨index,inside,found⟩
    exact ⟨⟨index,inside⟩,by simpa only [RealizabilityVerifier.BitGraph.edge,Nat.add_comm] using found⟩
  · rintro ⟨source,found⟩
    exact ⟨source.val,source.isLt,by simpa only [RealizabilityVerifier.BitGraph.edge,Nat.add_comm] using found⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def reachLoopRoles : Fin 14 ↪ Fin 17 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 17=>r.val) equal
def reachLoop17 : Routine 15:=mapRegisters reachLoopRoles (forEach 13 reachItem)
def reachLoop17Store (store : Store 15) (value : Bool) (tail bits : List Bool) : Store 15:=
  Function.update (Function.update (Function.update (Function.update store 13 [])
    5 (reachFold (store 0) (store 1) (store 2).length (store 3).length (store 4).length bits.length value::tail))
    3 (List.replicate bits.length true++store 3))
    4 ((List.replicate bits.length (store 2)).flatten++store 4)
theorem reachLoop17_executes (store : Store 15) (value : Bool) (tail bits : List Bool)
    (accumulated : store 5=value::tail) (counted : store 13=bits)
    (e6 : store 6=[]) (e7 : store 7=[])
    (e9 : store 9=[]) (e10 : store 10=[]) (e11 : store 11=[]) (e12 : store 12=[]) :
    ∃ time ≤ bits.length*(60*((store 0).length+(store 1).length+(store 2).length+
        (store 3).length+(store 4).length+1+bits.length*((store 2).length+1))+2)+1,
      Executes reachLoop17 store time (reachLoop17Store store value tail bits):=by
  let original:Store 12:=store ∘ reachLoopRoles
  obtain ⟨time,bound,ran⟩:=reachLoop_executes original value tail bits accumulated counted e6 e7 e9 e10 e11 e12
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame (forEach 13 reachItem) reachLoopRoles store _ original
    (reachLoopStore original value tail bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [reachLoop17Store,reachLoopStore,original,reachLoopRoles]
  · intro r outside
    have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
    have n4 : r≠4:=by intro same;subst r;exact outside 4 rfl
    have n5 : r≠5:=by intro same;subst r;exact outside 5 rfl
    have n13 : r≠13:=by intro same;subst r;exact outside 13 rfl
    simp [reachLoop17Store,n3,n4,n5,n13]
end Counting.StackMachine.RealizabilityCheck
end


