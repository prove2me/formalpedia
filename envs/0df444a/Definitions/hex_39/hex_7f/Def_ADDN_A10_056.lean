-- Prove2me | Definitions.hex_39.hex_7f.Def_ADDN_A10_056
-- name    : ADDN_A10_056
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:50.340426+00:00
-- url     : https://prove2.me/theorems/397ff374-032b-5314-bace-1381aa9934af
-- title:
--   ADDN library part A10_056
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagCanonicalLevelCalls`, `Counting.StackDagCanonicalOneLevel`, `Counting.StackDagCanonicalOuterState`, `Counting.StackDagCanonicalOuterLoop`, `Counting.StackDagCanonicalOutput`, `Counting.StackDagCanonicalOuterOutput`, `Counting.StackDagCanonicalComplete`, `Counting.NetworkVistaRunInitialRead`, `Counting.NetworkVistaRunInitialViews`, `Counting.NetworkVistaRunInitialHeader`, `Counting.NetworkVistaRunInitial`, `Counting.NetworkVistaRunState`, `Counting.NetworkVistaRunInitialState`, `Counting.NetworkVistaRunLoopBase`, `Counting.NetworkVistaRunRoundPrepare`, `Counting.StackRealizabilityCallInputs` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A09_038`, `Definitions.Def_ADDN_A08_048`, `Definitions.Def_ADDN_A09_053`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_f1.hex_98.Def_ADDN_A09_038
import Definitions.hex_b6.hex_b6.Def_ADDN_A08_048
import Definitions.hex_8a.hex_e8.Def_ADDN_A09_053
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def levelCollectRoles : Fin 96 ↪ Fin 130 where
  toFun i := ![127,101,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,128,122,83,84,126,86,87,88,89,90,91,92,93,94,95] i
  inj' := by decide
def levelCollect : Routine 128 := relocate collectRecords levelCollectRoles
theorem levelCollect_executes (data : Fin 30 → List Bool)
    (source : Vista) (mapping : Array Nat) (level : Nat)
    (sourceAt : data 27=(Encoding.array Encoding.node).encode source.nodes)
    (mapAt : data 1=(Encoding.array Encoding.natural).encode mapping)
    (levelAt : data 22=level.bits) (flag : data 28=[true]) (vacant : data 26=[]) :
    ∃ time ≤ collectCoefficient*((data 27).length+(data 1).length+(data 22).length+1)^8,
      Executes levelCollect (file data) time
        (file (Function.update (Function.update data 27 []) 26
          ((Encoding.list Sort.recordCodec).encode (collectEntries mapping level 0 source.nodes.toList).reverse))) := by
  let store := file data ∘ levelCollectRoles
  obtain ⟨time,bound,ran⟩ := collectRecords_polynomial store mapping source.nodes.toList level
    (by simpa [store,levelCollectRoles,file,Encoding.array,Encoding.transport] using sourceAt)
    (by simpa [store,levelCollectRoles,file] using mapAt)
    (by simpa [store,levelCollectRoles,file] using levelAt)
    (by simpa [store,levelCollectRoles,file] using flag)
    (by simp [store,levelCollectRoles,file]) (by simp [store,levelCollectRoles,file])
    (by simpa [store,levelCollectRoles,file] using vacant)
    (by simp [store,levelCollectRoles,file])
    (by intro r low high n64;fin_cases r <;> simp_all [store,levelCollectRoles,file])
  have wide := relocate_executes collectRecords levelCollectRoles (file data) time _ ran
  simp only [collectedStore,store,relocatedStore_update,relocatedStore_original] at wide
  have a : levelCollectRoles 0=context 27 := by simp [levelCollectRoles,context]
  have b : levelCollectRoles 85=context 26 := by simp [levelCollectRoles,context]
  rw [a,b,file_update,file_update] at wide
  refine ⟨time,?_,wide⟩
  simpa [store,levelCollectRoles,file] using bound
def levelSortRoles : Fin 96 ↪ Fin 130 where
  toFun i := ![126,129,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] i
  inj' := by decide
def levelSort : Routine 128 := relocate Sort.completeSort levelSortRoles
theorem levelSort_executes (data : Fin 30 → List Bool) (records : List Sort.Record)
    (sourceAt : data 26=Sort.sortInput records) (vacant : data 29=[]) :
    ∃ time ≤ 30000*((data 26).length+1)^5,
      Executes levelSort (file data) time
        (file (Function.update (Function.update data 26 []) 29 (Sort.sortOutput records))) := by
  obtain ⟨time,bound,ran⟩ := Sort.completeSort_executes records
  have initial : file data ∘ levelSortRoles=inputStore 94 (Sort.sortInput records) := by
    funext r;fin_cases r <;> simp [levelSortRoles,file,inputStore,sourceAt,vacant]
  rw [←initial] at ran
  have final : outputStore 94 (Sort.sortOutput records)=
      Function.update (Function.update (file data ∘ levelSortRoles) 0 []) 1 (Sort.sortOutput records) := by
    rw [initial]
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> simp [outputStore,inputStore,r0,r1]
  rw [final] at ran
  have wide := relocate_executes Sort.completeSort levelSortRoles (file data) time _ ran
  rw [relocatedStore_update,relocatedStore_update,relocatedStore_original] at wide
  have a : levelSortRoles 0=context 26 := by simp [levelSortRoles,context]
  have b : levelSortRoles 1=context 29 := by simp [levelSortRoles,context]
  rw [a,b,file_update,file_update] at wide
  exact ⟨time,by simpa [sourceAt] using bound,wide⟩
def levelCommitRoles : Fin 96 ↪ Fin 130 where
  toFun i := ![0,101,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,102,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,128,82,83,84,85,86,87,88,89,90,91,129,93,94,95] i
  inj' := by decide
def levelCommit : Routine 128 := relocate commitRecords levelCommitRoles
def levelCommittedData (data : Fin 30 → List Bool) (state : CanonicalState) : Fin 30 → List Bool :=
  Function.update (Function.update (Function.update data
    1 ((Encoding.array Encoding.natural).encode state.2))
    2 ((Encoding.array Encoding.node).encode state.1)) 29 []
theorem levelCommit_executes (data : Fin 30 → List Bool) (state : CanonicalState)
    (records : List Sort.Record) (inside : ∀ record∈records,record.1 < state.2.size)
    (sourceAt : data 29=(Encoding.list Sort.recordCodec).encode records)
    (mapAt : data 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : data 2=(Encoding.array Encoding.node).encode state.1) (flag : data 28=[true]) :
    ∃ time ≤ commitRecordsCoefficient*((data 2).length+(data 1).length+(data 29).length+1)^9,
      Executes levelCommit (file data) time (file (levelCommittedData data (records.foldl commitRecord state))) := by
  let store := file data ∘ levelCommitRoles
  obtain ⟨time,bound,ran⟩ := commitRecords_polynomial store state records [] inside
    (by simpa [store,levelCommitRoles,file] using sourceAt)
    (by simpa [store,levelCommitRoles,file] using mapAt)
    (by simpa [store,levelCommitRoles,file] using poolAt)
    (by simpa [store,levelCommitRoles,file] using flag)
    (by simp [store,levelCommitRoles,file])
    (by intro r low n1 n64;fin_cases r <;> simp_all [store,levelCommitRoles,file])
  have wide := relocate_executes commitRecords levelCommitRoles (file data) time _ ran
  simp only [commitLoopResult,store,relocatedStore_update,relocatedStore_original] at wide
  have a : levelCommitRoles 92=context 29 := by simp [levelCommitRoles,context]
  have b : levelCommitRoles 1=context 1 := by simp [levelCommitRoles,context]
  have c : levelCommitRoles 64=context 2 := by simp [levelCommitRoles,context]
  have d : levelCommitRoles 93=93 := by simp [levelCommitRoles]
  rw [a,b,c,d,file_update,file_update,file_update] at wide
  have clean : Function.update (file (Function.update (Function.update (Function.update data 29 [])
      1 ((Encoding.array Encoding.natural).encode (records.foldl commitRecord state).2))
      2 ((Encoding.array Encoding.node).encode (records.foldl commitRecord state).1))) 93 [] =
      file (levelCommittedData data (records.foldl commitRecord state)) := by
    funext r
    by_cases r93:r=93
    · subst r;simp [file]
    · simp only [Function.update_of_ne r93]
      congr 1
      funext i
      by_cases i1:i=1 <;> by_cases i2:i=2 <;> by_cases i29:i=29 <;>
        simp [levelCommittedData,i1,i2,i29]
  rw [clean] at wide
  exact ⟨time,by simpa [store,levelCommitRoles,file] using bound,wide⟩
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
def oneLevel : Routine 128 :=
  sequence (copyExternal 20 27)
    (sequence (pushBit (context 28) true)
      (sequence levelCollect (sequence levelSort
        (sequence levelCommit (sequence (clearExternal 28)
          (DagValidation.incrementRoutine 127 0 (context 22) 1))))))
def oneLevelData (data : Fin 30 → List Bool) (next : CanonicalState) (level : Nat) : Fin 30 → List Bool :=
  Function.update (Function.update (Function.update data
    1 ((Encoding.array Encoding.natural).encode next.2))
    2 ((Encoding.array Encoding.node).encode next.1)) 22 (level+1).bits
def oneLevelCoefficient : Nat :=
  collectCoefficient*4^8+30000*101^5+commitRecordsCoefficient*103^9+10000
private theorem cap_power (a K exponent : Nat) {base : Nat} (bound : base ≤ a*K^3) :
    base^exponent ≤ a^exponent*K^(3*exponent) := by
  have h := Nat.pow_le_pow_left bound exponent
  simpa only [Nat.mul_pow,←Nat.pow_mul] using h
private theorem level_arithmetic (collectCoeff commitCoeff B source tc ts tm ti : Nat)
    (sourceBound : source ≤ B)
    (collectBound : tc ≤ collectCoeff*4^8*(B+1)^8)
    (sortBound : ts ≤ 30000*101^5*(B+1)^15)
    (commitBound : tm ≤ commitCoeff*103^9*(B+1)^27)
    (incrementBound : ti ≤ 4*B+7) :
    5*source+2+1+(1+1+(tc+1+(ts+1+(tm+1+(2+1+ti))))) ≤
      (collectCoeff*4^8+30000*101^5+commitCoeff*103^9+10000)*(B+1)^27 := by
  have positive : 1 ≤ B+1 := by omega
  have p8 : (B+1)^8 ≤ (B+1)^27 := Nat.pow_le_pow_right positive (by decide)
  have p15 : (B+1)^15 ≤ (B+1)^27 := Nat.pow_le_pow_right positive (by decide)
  have linear : B+1 ≤ (B+1)^27 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ (B+1)^27 := Nat.one_le_pow' _ _
  have c := collectBound.trans (Nat.mul_le_mul_left (collectCoeff*4^8) p8)
  have s := sortBound.trans (Nat.mul_le_mul_left (30000*101^5) p15)
  simp only [Nat.add_mul]
  omega
theorem oneLevel_executes (data : Fin 30 → List Bool) (source : Vista)
    (valid : NodesValid source) (state : CanonicalState) (level : Nat)
    (sameSize : state.2.size=source.nodes.size)
    (sourceAt : data 20=(Encoding.array Encoding.node).encode source.nodes)
    (mapAt : data 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : data 2=(Encoding.array Encoding.node).encode state.1)
    (levelAt : data 22=level.bits)
    (e26 : data 26=[]) (e27 : data 27=[]) (e28 : data 28=[]) (e29 : data 29=[])
    (B : Nat) (bounded : ∀r,(data r).length ≤ B) :
    ∃ time ≤ oneLevelCoefficient*(B+1)^27,
      Executes oneLevel (file data) time (file (oneLevelData data (canonicalLevel source state level) level)) := by
  let records := (collectEntries state.2 level 0 source.nodes.toList).reverse
  let sorted := Sort.insertFold records []
  have sortedEq : sorted=(Sort.indexedSignatures source state.2 (levelNodes source level)).insertionSort
      (fun a b=>Sort.recordLE a b=true) := by
    dsimp only [sorted,records,Sort.insertFold]
    rw [collectEntries_source,List.foldl_reverse]
    rfl
  have inside : ∀ record∈sorted,record.1 < state.2.size := by
    intro record member
    rw [sortedEq,List.mem_insertionSort] at member
    rw [←collectEntries_source] at member
    rw [sameSize]
    exact collectEntries_index_lt source state.2 level record member
  have stateEq : sorted.foldl commitRecord state=canonicalLevel source state level := by
    rw [sortedEq,canonicalLevel_records source valid]
  have copied := copyExternal_executes data 20 27 (by decide)
  rw [e27,List.append_nil] at copied
  let a := Function.update data 27 (data 20)
  have flagged := pushBit_executes (context 28) true (file a)
  rw [file_context,show a 28=[] by simp [a,e28],file_update] at flagged
  let b := Function.update a 28 [true]
  obtain ⟨tc,bc,rc⟩ := levelCollect_executes b source state.2 level
    (by simp [b,a,sourceAt]) (by simp [b,a,mapAt]) (by simp [b,a,levelAt])
    (by simp [b]) (by simp [b,a,e26])
  let c := Function.update (Function.update b 27 []) 26 ((Encoding.list Sort.recordCodec).encode records)
  obtain ⟨ts,bs,rs⟩ := levelSort_executes c records
    (by simp [c,Sort.sortInput]) (by simp [c,b,a,e29])
  let d := Function.update (Function.update c 26 []) 29 (Sort.sortOutput records)
  obtain ⟨tm,bm,rm⟩ := levelCommit_executes d state sorted inside
    (by simp [d,Sort.sortOutput,sorted]) (by simp [d,c,b,a,mapAt])
    (by simp [d,c,b,a,poolAt]) (by simp [d,c,b])
  let e := levelCommittedData d (sorted.foldl commitRecord state)
  have cleared := clearExternal_executes e 28
  rw [show e 28=[true] by simp [e,levelCommittedData,d,c,b],List.length_singleton] at cleared
  let f := Function.update e 28 []
  obtain ⟨ti,bi,ri⟩ := DagValidation.increment_natural 127 0 (context 22) 1
    (by decide) (by decide) (by decide) (file f) (by simp [file]) (by simp [file]) level
    (by simp [f,e,levelCommittedData,d,c,b,a,levelAt])
  rw [file_update] at ri
  have final : Function.update f 22 (level+1).bits=oneLevelData data (canonicalLevel source state level) level := by
    funext r
    fin_cases r <;> simp [oneLevelData,f,e,levelCommittedData,d,c,b,a,e26,e27,e28,e29,stateEq]
  rw [final] at ri
  have sourceBound : ((Encoding.array Encoding.node).encode source.nodes).length ≤ B := by
    rw [←sourceAt];exact bounded 20
  have mapBound : ((Encoding.array Encoding.natural).encode state.2).length ≤ B := by
    rw [←mapAt];exact bounded 1
  have poolBound : ((Encoding.array Encoding.node).encode state.1).length ≤ B := by
    rw [←poolAt];exact bounded 2
  have levelBound : level.size ≤ B := by
    have h := bounded 22
    rw [levelAt,Encoding.bits_length] at h
    exact h
  have nodesBound : source.nodes.size ≤ B :=
    (Encoding.array_size_le_length Encoding.node source.nodes
      (fun node _=>Encoding.node_positive_length node)).trans sourceBound
  have recordsBound : ((Encoding.list Sort.recordCodec).encode records).length ≤ 100*(B+1)^3 := by
    apply collectEntries_encoded_cap state.2 level 0 source.nodes.toList (B+1) (by omega)
    · simpa only [Encoding.array,Encoding.transport] using sourceBound.trans (Nat.le_succ B)
    · exact mapBound.trans (Nat.le_succ B)
    · simp only [Nat.zero_add,Array.length_toList];omega
  have sortedLength : (Sort.sortOutput records).length=((Encoding.list Sort.recordCodec).encode records).length := by
    simp [Sort.sortOutput,Encoding.list,Sort.insertFold_length,List.length_append,
      Sort.insertFold_encoded_length,Encoding.sequence]
  have collectBase : (b 27).length+(b 1).length+(b 22).length+1 ≤ 4*(B+1) := by
    have b20 := bounded 20
    have b1 := bounded 1
    have b22 := bounded 22
    simp only [b,a,Function.update_of_ne (show (27:Fin 30)≠28 by decide),Function.update_self,
      Function.update_of_ne (show (1:Fin 30)≠28 by decide),Function.update_of_ne (show (1:Fin 30)≠27 by decide),
      Function.update_of_ne (show (22:Fin 30)≠28 by decide),Function.update_of_ne (show (22:Fin 30)≠27 by decide)]
    omega
  have collectCost : tc ≤ collectCoefficient*4^8*(B+1)^8 := by
    have h := bc.trans (Nat.mul_le_mul_left collectCoefficient (Nat.pow_le_pow_left collectBase 8))
    simpa only [Nat.mul_pow,Nat.mul_assoc] using h
  have positive : 1 ≤ B+1 := by omega
  have linear : B+1 ≤ (B+1)^3 := Nat.le_self_pow (by decide) _
  have sortBase : (c 26).length+1 ≤ 101*(B+1)^3 := by
    simp only [c,Function.update_self];omega
  have sortCost : ts ≤ 30000*101^5*(B+1)^15 := by
    have h := bs.trans (Nat.mul_le_mul_left 30000 (cap_power 101 (B+1) 5 sortBase))
    simpa only [Nat.mul_assoc] using h
  have commitBase : (d 2).length+(d 1).length+(d 29).length+1 ≤ 103*(B+1)^3 := by
    have b2 := bounded 2
    have b1 := bounded 1
    simp only [d,c,b,a,Function.update_self,Function.update_of_ne (show (2:Fin 30)≠29 by decide),
      Function.update_of_ne (show (2:Fin 30)≠26 by decide),Function.update_of_ne (show (2:Fin 30)≠27 by decide),
      Function.update_of_ne (show (2:Fin 30)≠28 by decide),Function.update_of_ne (show (1:Fin 30)≠29 by decide),
      Function.update_of_ne (show (1:Fin 30)≠26 by decide),Function.update_of_ne (show (1:Fin 30)≠27 by decide),
      Function.update_of_ne (show (1:Fin 30)≠28 by decide),sortedLength]
    omega
  have commitCost : tm ≤ commitRecordsCoefficient*103^9*(B+1)^27 := by
    have h := bm.trans (Nat.mul_le_mul_left commitRecordsCoefficient (cap_power 103 (B+1) 9 commitBase))
    simpa only [Nat.mul_assoc] using h
  refine ⟨_,?_,copied.sequence (flagged.sequence (rc.sequence (rs.sequence (rm.sequence (cleared.sequence ri)))))⟩
  exact level_arithmetic collectCoefficient commitRecordsCoefficient B (data 20).length tc ts tm ti
    (bounded 20) collectCost sortCost commitCost (by omega)
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def canonicalData (source : Vista) (level : Nat) (counter : List Bool) : Fin 30 → List Bool := fun r=>
  match r.val with
  | 1 => (Encoding.array Encoding.natural).encode (canonicalPrefix source level).2
  | 2 => (Encoding.array Encoding.node).encode (canonicalPrefix source level).1
  | 20 => (Encoding.array Encoding.node).encode source.nodes
  | 22 => level.bits
  | 23 => List.replicate source.nodes.size true
  | 24 => counter
  | 25 => Encoding.natural.encode source.bottom
  | _ => []
theorem canonicalData_counter_update (source : Vista) (level : Nat) (counter rest : List Bool) :
    Function.update (canonicalData source level counter) 24 rest=canonicalData source level rest := by
  funext r
  fin_cases r <;> simp [canonicalData]
theorem initializeData_eq_canonicalData (source : Vista) :
    initializeData source=canonicalData source 0 (List.replicate source.nodes.size true) := by
  funext r
  fin_cases r <;> simp [initializeData,canonicalData,canonicalPrefix]
theorem canonicalData_bounded (source : Vista) (level : Nat) (counter : List Bool)
    (levels : level ≤ source.nodes.size) (remaining : counter.length ≤ source.nodes.size) :
    ∀ r,(canonicalData source level counter r).length ≤ 100*((Encoding.vista.encode source).length+1)^5 := by
  obtain ⟨pool,mapping,_⟩ := canonicalPrefix_encoded_polynomial source level levels
  have nBound := canonical_source_count_bound source
  have levelBits : level.bits.length ≤ (Encoding.vista.encode source).length := by
    rw [Encoding.bits_length]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (levels.trans nBound)
  have sourceBound : ((Encoding.array Encoding.node).encode source.nodes).length ≤ (Encoding.vista.encode source).length := by
    simp only [Encoding.vista,Encoding.transport,Encoding.product,Encoding.array,List.length_append]
    omega
  have bottomBound : (Encoding.natural.encode source.bottom).length ≤ (Encoding.vista.encode source).length := by
    simp only [Encoding.vista,Encoding.transport,Encoding.product,List.length_append]
    omega
  have linear : (Encoding.vista.encode source).length+1 ≤ ((Encoding.vista.encode source).length+1)^5 :=
    Nat.le_self_pow (by decide) _
  intro r
  fin_cases r <;> simp only [canonicalData,List.length_nil,List.length_replicate] <;> omega
theorem initialize_canonicalData_executes (source : Vista) :
    ∃ time ≤ initializeCoefficient*((Encoding.vista.encode source).length+1)^4,
      Executes initializeCanonical (inputStore 128 (Encoding.vista.encode source)) time
        (file (canonicalData source 0 (List.replicate source.nodes.size true))) := by
  simpa only [initializeData_eq_canonicalData] using initialize_executes source
theorem canonicalData_next (source : Vista) (level : Nat) (counter : List Bool) :
    Function.update (Function.update (Function.update (canonicalData source level counter)
      1 ((Encoding.array Encoding.natural).encode (canonicalLevel source (canonicalPrefix source level) level).2))
      2 ((Encoding.array Encoding.node).encode (canonicalLevel source (canonicalPrefix source level) level).1))
      22 (level+1).bits=canonicalData source (level+1) counter := by
  have next : canonicalPrefix source (level+1)=canonicalLevel source (canonicalPrefix source level) level := by
    simp [canonicalPrefix,List.range_succ]
  funext r
  fin_cases r <;> simp [canonicalData,next]
theorem canonicalPrefix_final (source : Vista) (valid : NodesValid source) (nonempty : 0 < source.nodes.size) :
    canonicalPrefix source source.nodes.size=canonicalState source :=
  canonicalState_by_size source valid nonempty
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
theorem canonicalLoop_executes (source : Vista) (routine : Routine 128) (bound : Nat)
    (each : ∀ (level : Fin source.nodes.size) (counter : List Bool),
      counter.length ≤ source.nodes.size →
      ∃ time ≤ bound, Executes routine (file (canonicalData source level.val counter)) time
        (file (canonicalData source (level.val+1) counter)))
    (level : Nat) (counter : List Bool) (within : level+counter.length ≤ source.nodes.size) :
    ∃ time ≤ counter.length*(bound+2)+1,
      Executes (forEach (context 24) routine) (file (canonicalData source level counter)) time
        (file (canonicalData source (level+counter.length) [])) := by
  induction counter generalizing level with
  | nil =>
    obtain ⟨run,halt⟩ := repeat_empty (context 24) routine (file (canonicalData source level []))
      (by simp [canonicalData])
    exact ⟨1,by simp,⟨1,file (canonicalData source level [])⟩,run,halt,by simp⟩
  | cons bit rest ih =>
    have levelBound : level < source.nodes.size := by simp only [List.length_cons] at within;omega
    obtain ⟨t0,b0,finish0,run0,halt0,store0⟩ := each ⟨level,levelBound⟩ rest
      (by simp only [List.length_cons] at within;omega)
    obtain ⟨t1,b1,finish1,run1,halt1,store1⟩ := ih (level+1)
      (by simp only [List.length_cons] at within;omega)
    have contents : file (canonicalData source level (bit::rest)) (context 24)=bit::rest := by simp [canonicalData]
    have consumed : Function.update (file (canonicalData source level (bit::rest))) (context 24) rest=
        file (canonicalData source level rest) := by rw [file_update,canonicalData_counter_update]
    have first := repeat_iteration (context 24) routine (file (canonicalData source level (bit::rest)))
      bit rest contents t0 finish0 (by simpa only [consumed] using run0) halt0
    refine ⟨t0+2+t1,?_,finish1,?_,halt1,?_⟩
    · simp only [List.length_cons];nlinarith
    · rw [Machine.run_add,first,Option.bind_some,store0]
      exact run1
    · simpa only [List.length_cons,show level+1+rest.length=level+(rest.length+1) by omega] using store1
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def outputLookupRoles : ReferenceWorkspace 116 :=
  ⟨![101,125,0,2,3,4,5,6,7,8,9,10,11,12],by decide⟩
def outputLookup : Routine 128 := referenceLookup 116 outputLookupRoles
def output : Routine 128 := sequence outputLookup
  (sequence (frameRoutine 127 0 1 2)
    (sequence (ofProgram (ListPrograms.copyProgram 127 (context 2) 1 0))
      (clearRegisters (workRegisters 128))))
theorem mappedBottom_bits_length (mapping : Array Nat) (bottom : Nat) :
    (mapping[bottom]?.getD 0).bits.length≤((Encoding.array Encoding.natural).encode mapping).length := by
  cases selected : mapping[bottom]? with
  | none => simp
  | some value =>
    have member : value∈mapping.toList := by
      have inside := (Array.getElem?_eq_some_iff.mp selected).1
      have same := (Array.getElem?_eq_some_iff.mp selected).2
      rw [←same]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem inside)
    have bounded := Encoding.array_member_length_le Encoding.natural mapping value member
    simp only [Option.getD_some,Encoding.natural_length,Encoding.bits_length] at bounded ⊢
    omega
theorem output_executes (data : Fin 30→List Bool) (pool : Array Executable.Node)
    (mapping : Array Nat) (bottom : Nat)
    (mapAt : data 1=(Encoding.array Encoding.natural).encode mapping)
    (poolAt : data 2=(Encoding.array Encoding.node).encode pool)
    (bottomAt : data 25=Encoding.natural.encode bottom)
    (B : Nat) (bounded : ∀r,(data r).length≤ B) :
    ∃time≤2200*(B+1)^3,
      Executes output (file data) time
        (outputStore 128 (Encoding.vista.encode ⟨pool,mapping[bottom]?.getD 0⟩)) := by
  obtain ⟨t0,b0,r0⟩ := referenceLookup_executes 116 outputLookupRoles (file data) mapping.toList bottom
    (by simpa [outputLookupRoles,file,Encoding.array,Encoding.transport] using mapAt)
    (by simpa [outputLookupRoles,file] using bottomAt) (by
      intro r n0 n1 n2
      fin_cases r <;> simp_all [outputLookupRoles,file])
  have nil : file data (outputLookupRoles 2)=[] := by simp [outputLookupRoles,file]
  rw [nil,List.append_nil] at r0
  let mapped := mapping[bottom]?.getD 0
  have lookupSame : (mapping.toList[bottom]?.getD 0)=mapped := by simp [mapped]
  rw [lookupSame] at r0
  change Executes outputLookup (file data) t0 (Function.update (file data) 0 mapped.bits) at r0
  let read := Function.update (file data) 0 mapped.bits
  have framing := frame_executes_updates 127 (0:Fin 130) 1 2
    (by decide) (by decide) (by decide) read (by simp [read,file])
  rw [show read 0=mapped.bits by simp [read],show read 1=[] by simp [read,file],List.append_nil] at framing
  let framed := Function.update (Function.update read 0 []) 1 (Encoding.natural.encode mapped)
  have copying := copy_executes 127 (context 2) 1 0 (by decide) (by decide) (by decide)
    framed (by simp [framed])
  have source : framed (context 2)=(Encoding.array Encoding.node).encode pool := by simp [framed,read,context,file,poolAt]
  have target : framed 1=Encoding.natural.encode mapped := by simp [framed]
  rw [source,target] at copying
  let word := Encoding.vista.encode (⟨pool,mapped⟩:Executable.Vista)
  have assembled : (Encoding.array Encoding.node).encode pool++Encoding.natural.encode mapped=word := rfl
  rw [assembled] at copying
  let written := Function.update framed 1 word
  have mappedBound : mapped.bits.length≤ B := by
    exact (mappedBottom_bits_length mapping bottom).trans (by rw [←mapAt];exact bounded 1)
  have poolBound : ((Encoding.array Encoding.node).encode pool).length≤ B := by
    rw [←poolAt];exact bounded 2
  have wordBound : word.length≤3*B+1 := by
    rw [←assembled,List.length_append,Encoding.natural_length,←Encoding.bits_length]
    omega
  have stateBound : ∀r,(written r).length≤3*B+1 := by
    intro r
    by_cases r0:r=0
    · subst r;simp [written,framed]
    by_cases r1:r=1
    · subst r;simpa [written] using wordBound
    simp only [written,framed,read,Function.update_of_ne r0,Function.update_of_ne r1]
    unfold file
    split
    · have h := bounded ⟨r.val-100,by omega⟩;omega
    · simp
  obtain ⟨t3,b3,r3⟩ := clearRegisters_executes (workRegisters 128) written (3*B+1) stateBound
  have final : clearedStore (workRegisters 128) written=outputStore 128 word := by
    funext r
    by_cases one:r=1
    · subst r;simp [clearedStore,workRegisters,written,outputStore]
    · simp [clearedStore,workRegisters,outputStore,one]
  rw [final] at r3
  have count : (workRegisters 128).length≤130 :=
    (List.length_filter_le _ _).trans_eq (by simp)
  have cleanBound := b3.trans (Nat.mul_le_mul_right (3*B+3) count)
  have dataBound : (file data (outputLookupRoles 0)).length+(file data (outputLookupRoles 1)).length+1≤2*(B+1) := by
    have first := bounded 1
    have last := bounded 25
    change (data 1).length+(data 25).length+1≤2*(B+1)
    omega
  have cube := Nat.pow_le_pow_left dataBound 3
  rw [Nat.mul_pow] at cube
  have lookupBound := b0.trans (Nat.mul_le_mul_left 200 cube)
  have linear : B+1≤(B+1)^3 := Nat.le_self_pow (by decide) _
  have one : 1≤(B+1)^3 := Nat.one_le_pow' _ _
  refine ⟨t0+1+(5*mapped.bits.length+4+1+(5*((Encoding.array Encoding.node).encode pool).length+2+1+t3)),?_,
    r0.sequence (framing.sequence (copying.sequence r3))⟩
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def canonicalOutputCoefficient : Nat := 2200*101^3
theorem output_canonicalData_executes (source : Vista) (valid : NodesValid source)
    (nonempty : 0 < source.nodes.size) :
    ∃ time ≤ canonicalOutputCoefficient*((Encoding.vista.encode source).length+1)^15,
      Executes output (file (canonicalData source source.nodes.size [])) time
        (outputStore 128 (Encoding.vista.encode (canonicalize source))) := by
  let state := canonicalPrefix source source.nodes.size
  let K := (Encoding.vista.encode source).length+1
  obtain ⟨time,bound,run⟩ := output_executes (canonicalData source source.nodes.size []) state.1 state.2
    source.bottom (by simp [canonicalData,state]) (by simp [canonicalData,state])
    (by simp [canonicalData]) (100*K^5) (canonicalData_bounded source source.nodes.size [] le_rfl (by simp))
  have final : (⟨state.1,state.2[source.bottom]?.getD 0⟩:Vista)=canonicalize source := by
    rw [canonicalize_eq_fold]
    rw [←canonicalPrefix_final source valid nonempty]
  rw [final] at run
  have positive : 1 ≤ K^5 := by dsimp [K];exact Nat.one_le_pow' _ _
  have base : 100*K^5+1 ≤ 101*K^5 := by omega
  have cube := Nat.pow_le_pow_left base 3
  rw [Nat.mul_pow,←Nat.pow_mul] at cube
  refine ⟨time,?_,run⟩
  calc
    time ≤ 2200*(100*K^5+1)^3 := bound
    _ ≤ 2200*(101^3*K^15) := Nat.mul_le_mul_left 2200 cube
    _ = canonicalOutputCoefficient*K^15 := (Nat.mul_assoc 2200 (101^3) (K^15)).symm
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine RealizabilityCall Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
private theorem countedCost_bound (C L count time : Nat) (countBound : count ≤ L)
    (bound : time ≤ count*(C*(L+1)^135+2)+1) :
    time ≤ (C+3)*(L+1)^136 := by
  have scaled := Nat.mul_le_mul_right (C*(L+1)^135+2) (show count ≤ L+1 by omega)
  have linear : L+1 ≤ (L+1)^136 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ (L+1)^136 := Nat.one_le_pow' _ _
  have powers : (L+1)*(C*(L+1)^135)=C*(L+1)^136 := by
    rw [pow_succ (L+1) 135]
    exact (Nat.mul_left_comm (L+1) C ((L+1)^135)).trans
      (congrArg (C*·) (Nat.mul_comm (L+1) ((L+1)^135)))
  simp only [Nat.mul_add] at scaled bound
  rw [powers] at scaled
  rw [Nat.add_mul]
  omega
private theorem completeCost_bound (C A D N a b c : Nat) (positive : 1 ≤ N)
    (first : a ≤ A*N^4) (middle : b ≤ (C+3)*N^136) (last : c ≤ D*N^15) :
    a+1+(b+1+c) ≤ (C+A+D+10)*N^136 := by
  have p4 : N^4 ≤ N^136 := Nat.pow_le_pow_right positive (by decide)
  have p15 : N^15 ≤ N^136 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ N^136 := one_le_pow₀ positive
  have f := first.trans (Nat.mul_le_mul_left A p4)
  have l := last.trans (Nat.mul_le_mul_left D p15)
  rw [Nat.add_mul] at middle
  simp only [Nat.add_mul]
  omega
def canonicalLevelCoefficient : Nat := oneLevelCoefficient*101^27
theorem oneLevel_canonicalData_executes (source : Vista) (valid : NodesValid source)
    (level : Fin source.nodes.size) (counter : List Bool) (count : counter.length ≤ source.nodes.size) :
    ∃ time ≤ canonicalLevelCoefficient*((Encoding.vista.encode source).length+1)^135,
      Executes oneLevel (file (canonicalData source level.val counter)) time
        (file (canonicalData source (level.val+1) counter)) := by
  let state := canonicalPrefix source level.val
  let K := (Encoding.vista.encode source).length+1
  have cap := canonicalData_bounded source level.val counter (Nat.le_of_lt level.isLt) count
  have sameSize := (canonicalPrefix_encoded_polynomial source level.val (Nat.le_of_lt level.isLt)).2.2
  obtain ⟨time,bound,run⟩ := oneLevel_executes (canonicalData source level.val counter) source valid state level.val
    sameSize (by simp [canonicalData]) (by simp [canonicalData,state]) (by simp [canonicalData,state])
    (by simp [canonicalData]) (by simp [canonicalData]) (by simp [canonicalData])
    (by simp [canonicalData]) (by simp [canonicalData]) (100*K^5) cap
  have final : oneLevelData (canonicalData source level.val counter)
      (canonicalLevel source state level.val) level.val=canonicalData source (level.val+1) counter :=
    canonicalData_next source level.val counter
  rw [final] at run
  have positive : 1 ≤ K^5 := by dsimp [K];exact Nat.one_le_pow' _ _
  have base : 100*K^5+1 ≤ 101*K^5 := by omega
  have power := Nat.pow_le_pow_left base 27
  rw [Nat.mul_pow,←Nat.pow_mul] at power
  refine ⟨time,?_,run⟩
  calc
    time ≤ oneLevelCoefficient*(100*K^5+1)^27 := bound
    _ ≤ oneLevelCoefficient*(101^27*K^135) := Nat.mul_le_mul_left oneLevelCoefficient power
    _ = canonicalLevelCoefficient*K^135 := (Nat.mul_assoc oneLevelCoefficient (101^27) (K^135)).symm
def allCanonicalLevels : Routine 128 := forEach (context 24) oneLevel
theorem allCanonicalLevels_executes (source : Vista) (valid : NodesValid source) :
    ∃ time ≤ (canonicalLevelCoefficient+3)*((Encoding.vista.encode source).length+1)^136,
      Executes allCanonicalLevels (file (canonicalData source 0 (List.replicate source.nodes.size true))) time
        (file (canonicalData source source.nodes.size [])) := by
  obtain ⟨time,bound,run⟩ := canonicalLoop_executes source oneLevel
    (canonicalLevelCoefficient*((Encoding.vista.encode source).length+1)^135)
    (fun level counter count=>oneLevel_canonicalData_executes source valid level counter count)
    0 (List.replicate source.nodes.size true) (by simp)
  simp only [List.length_replicate,Nat.zero_add] at bound run
  exact ⟨time,countedCost_bound _ _ _ _ (canonical_source_count_bound source) bound,run⟩
def completeCanonical : Routine 128 := sequence initializeCanonical (sequence allCanonicalLevels output)
def completeCanonicalCoefficient : Nat :=
  canonicalLevelCoefficient+initializeCoefficient+canonicalOutputCoefficient+10
theorem completeCanonical_executes (source : Vista) (valid : NodesValid source)
    (nonempty : 0 < source.nodes.size) :
    ∃ time ≤ completeCanonicalCoefficient*((Encoding.vista.encode source).length+1)^136,
      Executes completeCanonical (inputStore 128 (Encoding.vista.encode source)) time
        (outputStore 128 (Encoding.vista.encode (canonicalize source))) := by
  obtain ⟨t0,b0,r0⟩ := initialize_canonicalData_executes source
  obtain ⟨t1,b1,r1⟩ := allCanonicalLevels_executes source valid
  obtain ⟨t2,b2,r2⟩ := output_canonicalData_executes source valid nonempty
  refine ⟨_,?_,r0.sequence (r1.sequence r2)⟩
  exact completeCost_bound canonicalLevelCoefficient initializeCoefficient canonicalOutputCoefficient
    _ _ _ _ (by omega) b0 b1 b2
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initialRead : Routine 128 := sequence (move 127 0 (context 20) 3)
  (sequence (pushBit (context 4) true)
    (NetworkCertificate.consumeField NetworkRecognition.booleans 20 1))
def initialReadData (input : Simulation.Input) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (fun _=>[]) 4 [true])
    20 ((Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode input.rounds))
    1 ((Encoding.array Encoding.boolean).encode input.leaders)
def initialReadBudget (input : Simulation.Input) : Nat :=
  Complexity.polynomial NetworkRecognition.booleans.coefficient NetworkRecognition.booleans.exponent
    (Encoding.networkInput.encode input).length+20*(Encoding.networkInput.encode input).length+20
theorem initialRead_executes (input : Simulation.Input) :
    ∃ time ≤ initialReadBudget input,
      Executes initialRead (inputStore 128 (Encoding.networkInput.encode input)) time
        (file (initialReadData input)) := by
  let word := Encoding.networkInput.encode input
  let data : Fin 30→List Bool := Function.update (fun _=>[]) 20 word
  have moving := move_executes 127 (0:Fin 130) (context 20) 3
    (by decide) (by decide) (by decide) (inputStore 128 word) rfl
  rw [show inputStore 128 word 0=word by rfl,
    show inputStore 128 word (context 20)=[] by rfl,List.append_nil] at moving
  have moved : Function.update (Function.update (inputStore 128 word) (context 20) word) 0 []=file data := by
    funext r
    by_cases h0:r=0
    · subst r;simp [file,context]
    · by_cases h20:r=context 20
      · subst r;simp [data,context,file]
      · have nd : ∀h:100≤ r.val,(⟨r.val-100,by omega⟩:Fin 30)≠20 := by
          intro h same
          apply h20
          apply Fin.ext
          have sameVal := congrArg Fin.val same
          change r.val-100=20 at sameVal
          change r.val=100+20
          omega
        simp [file,data,inputStore,h0,h20]
        intro h
        exact Function.update_of_ne (nd h) word (fun _=>[])
  rw [moved] at moving
  have flag := pushBit_executes (context 4) true (file data)
  rw [file_context,show data 4=[] by simp [data],file_update] at flag
  let ready := Function.update data 4 [true]
  obtain ⟨time,bound,read⟩ := NetworkCertificate.consumeField_executes NetworkRecognition.booleans
    ready 20 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    input.leaders ((Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode input.rounds)
    true [] (by rfl) (by simp [ready]) (by simp [ready,data]) (by simp [ready,data])
  have final : Function.update (Function.update ready 20
      ((Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode input.rounds))
      1 ((Encoding.array Encoding.boolean).encode input.leaders)=initialReadData input := by
    funext r
    fin_cases r <;> simp [ready,data,initialReadData]
  rw [final] at read
  have source : ready 20=word := by simp [ready,data]
  rw [source] at bound
  dsimp only [word] at bound
  exact ⟨_,by dsimp only [initialReadBudget,word];omega,
    moving.sequence (flag.sequence read)⟩
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initialRoles : Fin 21 ↪ Fin 130 :=
  ⟨![122,115,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,123,18,19,102],by decide⟩
def initializeViews : Routine 128 :=
  sequence (copyExternal 1 23)
    (sequence (pushBit (context 15) true) (relocate initialPrefix initialRoles))
def initializedViews (data : Fin 30→List Bool) (leaders : Array Bool) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update data 15 [true])
    22 (List.replicate leaders.size true))
    2 ((Encoding.array Encoding.vista).encode (leaders.map Executable.initialVista))
theorem initializeViews_executes (data : Fin 30→List Bool) (leaders : Array Bool)
    (encoded : data 1=(Encoding.array Encoding.boolean).encode leaders)
    (e2 : data 2=[]) (e15 : data 15=[]) (e22 : data 22=[]) (e23 : data 23=[]) :
    ∃ time ≤ 2010*((data 1).length+1)^3,
      Executes initializeViews (file data) time (file (initializedViews data leaders)) := by
  have copied := copyExternal_executes data 1 23 (by decide)
  rw [e23,List.append_nil] at copied
  let a := Function.update data 23 (data 1)
  have flag := pushBit_executes (context 15) true (file a)
  rw [file_context,show a 15=[] by simp [a,e15],file_update] at flag
  let b := Function.update a 15 [true]
  obtain ⟨time,bound,run⟩ := initialPrefix_executes (file b ∘ initialRoles) true []
    (by simp [b,initialRoles,file])
    (by
      intro r small different
      fin_cases r <;> simp_all [initialRoles,file,b,a])
    (by simp [initialRoles,file]) (by simp [initialRoles,file])
    (by simp [initialRoles,b,a,e2,file]) leaders.toList []
    (by simp [initialRoles,b,a,encoded,Encoding.array,Encoding.transport,file])
  have relocated : Executes (relocate initialPrefix initialRoles) (file b) time
      (file (initializedViews data leaders)) := by
    apply relocate_executes_frame initialPrefix initialRoles (file b)
      (file (initializedViews data leaders)) (file b ∘ initialRoles)
      (initialPrefixStore (file b ∘ initialRoles) leaders.toList []) time rfl
    · intro r
      fin_cases r <;>
        simp [initialPrefixStore,initialRoles,initializedViews,b,a,e23,
          Encoding.array,Encoding.transport,file]
    · intro r outside
      have n122 : r≠context 22 := by simpa [initialRoles,context] using (outside 0).symm
      have n123 : r≠context 23 := by simpa [initialRoles,context] using (outside 17).symm
      have n102 : r≠context 2 := by simpa [initialRoles,context] using (outside 20).symm
      rw [show file (initializedViews data leaders)=
        Function.update (Function.update (Function.update (file b) (context 23) [])
          (context 22) (List.replicate leaders.size true))
          (context 2) ((Encoding.array Encoding.vista).encode (leaders.map Executable.initialVista)) by
            rw [file_update,file_update,file_update]
            congr 1
            funext i
            fin_cases i <;> simp [initializedViews,b,a,e23]]
      simp [n122,n123,n102]
    · exact run
  have source : (file b ∘ initialRoles) 17=data 1 := by simp [initialRoles,b,a,file]
  rw [source] at bound
  have linear : (data 1).length+1≤((data 1).length+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,copied.sequence (flag.sequence relocated)⟩
  omega
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
def initialRoundRoles : FullListWorkspace 113 :=
  ⟨![120,104,0,1,121,2,3,4,5,6,7,8,9,10,11,12,13],by decide⟩
def initialRoundHeader : Routine 128 := readListHeader 113 initialRoundRoles
def initialRoundData (data : Fin 30→List Bool) (rounds : Array Simulation.RoundGraph) : Fin 30→List Bool :=
  Function.update (Function.update data 20
    (Encoding.sequence (Encoding.array (Encoding.array Encoding.natural)) rounds.toList))
    21 (List.replicate rounds.size true)
theorem initialRoundHeader_executes (data : Fin 30→List Bool) (rounds : Array Simulation.RoundGraph)
    (encoded : data 20=(Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode rounds)
    (flag : data 4=[true]) (empty : data 21=[]) :
    ∃ time ≤ 1820*((data 20).length+1)^3,
      Executes initialRoundHeader (file data) time (file (initialRoundData data rounds)) := by
  obtain ⟨time,bound,run⟩ := readListHeader_canonical 113 initialRoundRoles (file data) true []
    (by simp [initialRoundRoles,flag,file])
    (by
      intro i mem
      fin_cases i <;> simp_all [initialRoundRoles,file])
    (Encoding.array (Encoding.array Encoding.natural))
    (Encoding.array_length_positive (Encoding.array Encoding.natural)) rounds.toList []
    (by simp [initialRoundRoles,file,encoded,Encoding.array,Encoding.transport])
  have src : file data (initialRoundRoles 0)=data 20 := by rfl
  rw [src] at bound
  have output : Function.update (Function.update (file data) (initialRoundRoles 0)
      (Encoding.sequence (Encoding.array (Encoding.array Encoding.natural)) rounds.toList++[]))
      (initialRoundRoles 4) (List.replicate rounds.toList.length true)=file (initialRoundData data rounds) := by
    change Function.update (Function.update (file data) (context 20) _) (context 21) _=_
    simp only [List.append_nil,Array.length_toList,file_update,initialRoundData]
  rw [output] at run
  exact ⟨time,bound,run⟩
def initialPopulationRoles : PowerWorkspace 125 := ⟨![122,123,0,1,2],by decide⟩
def initialPopulation : Routine 128 := emitNatural 125 initialPopulationRoles
theorem initialPopulation_executes (data : Fin 30→List Bool) (empty : data 23=[]) :
    ∃ time ≤ 20*((data 22).length+1)^2,
      Executes initialPopulation (file data) time
        (file (Function.update data 23 (Encoding.natural.encode (data 22).length))) := by
  obtain ⟨time,bound,run⟩ := emitNatural_executes 125 initialPopulationRoles (file data)
    (by simp [initialPopulationRoles,file]) (by simp [initialPopulationRoles,file])
    (by simp [initialPopulationRoles,file])
  change time≤20*((data 22).length+1)^2 at bound
  change Executes initialPopulation (file data) time
    (Function.update (file data) (context 23) (Encoding.natural.encode (data 22).length++data 23)) at run
  rw [empty,List.append_nil,file_update] at run
  exact ⟨time,bound,run⟩
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def setup : Routine 128 := sequence initialRead (sequence initializeViews
  (sequence initialRoundHeader (sequence initialPopulation
    (sequence (pushBit (context 0) false)
      (sequence (clearExternal 4) (clearExternal 15))))))
def setupData (input : Simulation.Input) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (fun _=>[]) 0 (Encoding.natural.encode 0))
      1 ((Encoding.array Encoding.boolean).encode input.leaders))
      2 ((Encoding.array Encoding.vista).encode (input.leaders.map Executable.initialVista)))
      20 (Encoding.sequence (Encoding.array (Encoding.array Encoding.natural)) input.rounds.toList))
      21 (List.replicate input.rounds.size true))
      22 (List.replicate input.leaders.size true))
      23 (Encoding.natural.encode input.leaders.size)
def setupCoefficient : Nat := NetworkRecognition.booleans.coefficient+5000
theorem setup_executes (input : Simulation.Input) :
    ∃ time ≤ setupCoefficient*((Encoding.networkInput.encode input).length+1)^3,
      Executes setup (inputStore 128 (Encoding.networkInput.encode input)) time (file (setupData input)) := by
  obtain ⟨tr,br,rr⟩ := initialRead_executes input
  let a := initialReadData input
  obtain ⟨tv,bv,rv⟩ := initializeViews_executes a input.leaders
    (by simp [a,initialReadData]) (by simp [a,initialReadData])
    (by simp [a,initialReadData]) (by simp [a,initialReadData]) (by simp [a,initialReadData])
  let b := initializedViews a input.leaders
  obtain ⟨th,bh,rh⟩ := initialRoundHeader_executes b input.rounds
    (by simp [b,initializedViews,a,initialReadData])
    (by simp [b,initializedViews,a,initialReadData])
    (by simp [b,initializedViews,a,initialReadData])
  let c := initialRoundData b input.rounds
  obtain ⟨tn,bn,rn⟩ := initialPopulation_executes c
    (by simp [c,initialRoundData,b,initializedViews,a,initialReadData])
  let d := Function.update c 23 (Encoding.natural.encode (c 22).length)
  have push := pushBit_executes (context 0) false (file d)
  rw [file_context,show d 0=[] by simp [d,c,initialRoundData,b,initializedViews,a,initialReadData],file_update] at push
  let e := Function.update d 0 [false]
  have firstClear := clearExternal_executes e 4
  rw [show e 4=[true] by simp [e,d,c,initialRoundData,b,initializedViews,a,initialReadData],List.length_singleton] at firstClear
  let f := Function.update e 4 []
  have lastClear := clearExternal_executes f 15
  rw [show f 15=[true] by simp [f,e,d,c,initialRoundData,b,initializedViews],List.length_singleton] at lastClear
  have final : Function.update f 15 []=setupData input := by
    funext r
    fin_cases r <;> simp [f,e,d,c,initialRoundData,b,initializedViews,a,initialReadData,setupData,Encoding.natural,Encoding.frame]
  rw [final] at lastClear
  refine ⟨_,?_,rr.sequence (rv.sequence (rh.sequence (rn.sequence (push.sequence (firstClear.sequence lastClear)))))⟩
  have a1 : a 1=(Encoding.array Encoding.boolean).encode input.leaders := by simp [a,initialReadData]
  have b20 : b 20=(Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode input.rounds := by
    simp [b,initializedViews,a,initialReadData]
  have c22 : (c 22).length=input.leaders.size := by simp [c,initialRoundData,b,initializedViews]
  rw [a1] at bv
  rw [b20] at bh
  rw [c22] at bn
  let L := (Encoding.networkInput.encode input).length
  have leadersBound : ((Encoding.array Encoding.boolean).encode input.leaders).length≤ L := by
    dsimp only [L];rw [Encoding.networkInput_length];omega
  have roundsBound : ((Encoding.array (Encoding.array (Encoding.array Encoding.natural))).encode input.rounds).length≤ L := by
    dsimp only [L];rw [Encoding.networkInput_length];omega
  have nBound : input.leaders.size≤ L := Encoding.network_agents_le_length input
  have p2 : (L+1)^2≤(L+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have p1 : L+1≤(L+1)^3 := Nat.le_self_pow (by decide) _
  have viewsBound : tv≤2010*(L+1)^3 := bv.trans (by gcongr)
  have headerBound : th≤1820*(L+1)^3 := bh.trans (by gcongr)
  have populationBound : tn≤20*(L+1)^3 := bn.trans (by calc
    20*(input.leaders.size+1)^2≤20*(L+1)^2 := by gcongr
    _≤20*(L+1)^3 := Nat.mul_le_mul_left _ p2)
  change tr≤ NetworkRecognition.booleans.coefficient*(L+1)^3+20*L+20 at br
  change _ ≤ setupCoefficient*(L+1)^3
  dsimp only [setupCoefficient]
  nlinarith
end Counting.StackMachine.NetworkVista.Run
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
def matrixCodec := Encoding.array (Encoding.array Encoding.natural)
def stateData (input : Simulation.Input) (depth : Nat) (counter : List Bool) : Fin 30→List Bool :=
  fun r=>match r.val with
  | 0 => Encoding.natural.encode depth
  | 1 => (Encoding.array Encoding.boolean).encode input.leaders
  | 2 => (Encoding.array Encoding.vista).encode (Encoding.rawInputVistaArrayRun input depth)
  | 20 => Encoding.sequence matrixCodec (input.rounds.toList.drop depth)
  | 21 => counter
  | 22 => List.replicate input.leaders.size true
  | 23 => Encoding.natural.encode input.leaders.size
  | _ => []
theorem viewArray_length_bound (input : Simulation.Input) (depth : Nat)
    (within : depth ≤ input.rounds.size) :
    ((Encoding.array Encoding.vista).encode (Encoding.rawInputVistaArrayRun input depth)).length ≤ 
      203*((Encoding.networkInput.encode input).length+1)^6 := by
  let L := (Encoding.networkInput.encode input).length
  have count := Encoding.network_agents_le_length input
  have header : input.leaders.size.size ≤ input.leaders.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have entries : ((Encoding.rawInputVistaArrayRun input depth).toList.map
      (fun view=>(Encoding.vista.encode view).length)).sum ≤ input.leaders.size*(200*(L+1)^5) := by
    rw [Encoding.rawInputVistaArrayRun_eq,Array.toList_ofFn]
    have bound := List.sum_le_sum (l:=List.ofFn (Encoding.rawInputVistaRun input depth))
      (f:=fun view=>(Encoding.vista.encode view).length) (g:=fun _=>200*(L+1)^5) (by
        intro view member
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
        exact Encoding.rawInputVistaRun_encoding_length input depth within i)
    simpa only [List.map_const',List.sum_replicate,List.length_ofFn,smul_eq_mul] using bound
  rw [Encoding.array_length,Encoding.rawInputVistaArrayRun_eq,Array.size_ofFn]
  rw [Encoding.rawInputVistaArrayRun_eq] at entries
  have scale := Nat.mul_le_mul_right (200*(L+1)^5) (show input.leaders.size ≤ L+1 by omega)
  have linear : L+1 ≤ (L+1)^6 := Nat.le_self_pow (by decide) _
  change _  ≤  203*(L+1)^6
  nlinarith only [entries,scale,header,count,linear,show (L+1)*(200*(L+1)^5)=200*(L+1)^6 by ring]
theorem remainingMatrices_length_bound (input : Simulation.Input) (depth : Nat) :
    (Encoding.sequence matrixCodec (input.rounds.toList.drop depth)).length ≤ 
      (Encoding.networkInput.encode input).length := by
  have split := List.take_append_drop depth input.rounds.toList
  have length : (Encoding.sequence matrixCodec input.rounds.toList).length=
      (Encoding.sequence matrixCodec (input.rounds.toList.take depth)).length+
      (Encoding.sequence matrixCodec (input.rounds.toList.drop depth)).length := by
    conv_lhs => arg 1;arg 2;rw [←split]
    simp only [Encoding.sequence_length,List.map_append,List.sum_append]
  have whole : (Encoding.sequence matrixCodec input.rounds.toList).length ≤ 
      (Encoding.networkInput.encode input).length := by
    rw [Encoding.networkInput_length]
    simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append,matrixCodec]
    omega
  omega
def stateCapacity (input : Simulation.Input) : Nat :=
  1000*((Encoding.networkInput.encode input).length+1)^6
theorem stateData_bounded (input : Simulation.Input) (depth : Nat) (counter : List Bool)
    (within : depth ≤ input.rounds.size) (count : counter.length ≤ input.rounds.size) :
    ∀ r,(stateData input depth counter r).length ≤ stateCapacity input := by
  have views := viewArray_length_bound input depth within
  have remaining := remainingMatrices_length_bound input depth
  have agents := Encoding.network_agents_le_length input
  have rounds := Encoding.network_rounds_le_length input
  have dep : depth.size ≤ depth := Nat.size_le.mpr Nat.lt_two_pow_self
  have pop : input.leaders.size.size ≤ input.leaders.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have leaders : ((Encoding.array Encoding.boolean).encode input.leaders).length ≤ 
      (Encoding.networkInput.encode input).length := by rw [Encoding.networkInput_length];omega
  have linear : (Encoding.networkInput.encode input).length+1 ≤ 
      ((Encoding.networkInput.encode input).length+1)^6 := Nat.le_self_pow (by decide) _
  intro r
  fin_cases r <;> simp only [stateData,Encoding.natural_length,List.length_replicate,List.length_nil]
  all_goals dsimp only [stateCapacity];omega
end Counting.StackMachine.NetworkVista.Run
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista.Run
theorem setupData_eq_stateData (input : Simulation.Input) :
    setupData input=stateData input 0 (List.replicate input.rounds.size true) := by
  funext r
  fin_cases r <;> simp [setupData,stateData,Encoding.rawInputVistaArrayRun_initial,matrixCodec]
theorem setup_state_executes (input : Simulation.Input) :
    ∃ time ≤ setupCoefficient*((Encoding.networkInput.encode input).length+1)^3,
      setup.Executes (Routine.inputStore 128 (Encoding.networkInput.encode input)) time
        (RealizabilityCall.file (stateData input 0 (List.replicate input.rounds.size true))) := by
  simpa only [setupData_eq_stateData] using setup_executes input
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
theorem stateData_counter_update (input : Simulation.Input) (depth : Nat) (counter rest : List Bool) :
    Function.update (stateData input depth counter) 21 rest=stateData input depth rest := by
  funext r
  fin_cases r <;> simp [stateData]
theorem roundLoop_executes (input : Simulation.Input) (routine : Routine 128) (bound : Nat)
    (each : ∀ (depth : Fin input.rounds.size) (counter : List Bool),
      counter.length ≤ input.rounds.size →
      ∃ time ≤ bound, Executes routine (file (stateData input depth.val counter)) time
        (file (stateData input (depth.val+1) counter)))
    (depth : Nat) (counter : List Bool) (within : depth+counter.length ≤ input.rounds.size) :
    ∃ time ≤ counter.length*(bound+2)+1,
      Executes (forEach (context 21) routine) (file (stateData input depth counter)) time
        (file (stateData input (depth+counter.length) [])) := by
  induction counter generalizing depth with
  | nil =>
    obtain ⟨run,halt⟩ := repeat_empty (context 21) routine (file (stateData input depth []))
      (by simp [stateData])
    exact ⟨1,by simp,⟨1,file (stateData input depth [])⟩,run,halt,by simp⟩
  | cons bit rest ih =>
    have depthBound : depth < input.rounds.size := by simp only [List.length_cons] at within;omega
    obtain ⟨t0,b0,finish0,run0,halt0,store0⟩ := each ⟨depth,depthBound⟩ rest
      (by simp only [List.length_cons] at within;omega)
    obtain ⟨t1,b1,finish1,run1,halt1,store1⟩ := ih (depth+1)
      (by simp only [List.length_cons] at within;omega)
    have contents : file (stateData input depth (bit::rest)) (context 21)=bit::rest := by simp [stateData]
    have consumed : Function.update (file (stateData input depth (bit::rest))) (context 21) rest=
        file (stateData input depth rest) := by rw [file_update,stateData_counter_update]
    have first := repeat_iteration (context 21) routine (file (stateData input depth (bit::rest)))
      bit rest contents t0 finish0 (by simpa only [consumed] using run0) halt0
    refine ⟨t0+2+t1,?_,finish1,?_,halt1,?_⟩
    · simp only [List.length_cons];nlinarith
    · rw [Machine.run_add,first,Option.bind_some,store0]
      exact run1
    · simpa only [List.length_cons,show depth+1+rest.length=depth+(rest.length+1) by omega] using store1
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def prepareRound : Routine 128 := sequence (pushBit (context 4) true)
  (sequence (NetworkCertificate.consumeField NetworkRecognition.matrix 20 3)
    (sequence (clearExternal 4) (copyExternal 22 6)))
def preparedRound (data : Fin 30→List Bool) (matrix : Simulation.RoundGraph) (suffix : List Bool) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update data 20 suffix)
    3 ((Encoding.array (Encoding.array Encoding.natural)).encode matrix)) 6 (data 22)
def prepareRoundBudget (data : Fin 30→List Bool) : Nat :=
  Complexity.polynomial NetworkRecognition.matrix.coefficient NetworkRecognition.matrix.exponent (data 20).length+
    14*(data 20).length+5*(data 22).length+22
theorem prepareRound_executes (data : Fin 30→List Bool) (matrix : Simulation.RoundGraph)
    (suffix : List Bool)
    (source : data 20=(Encoding.array (Encoding.array Encoding.natural)).encode matrix++suffix)
    (e3 : data 3=[]) (e4 : data 4=[]) (e5 : data 5=[]) (e6 : data 6=[]) :
    ∃ time ≤ prepareRoundBudget data, Executes prepareRound (file data) time
      (file (preparedRound data matrix suffix)) := by
  have flag := pushBit_executes (context 4) true (file data)
  rw [file_context,e4,file_update] at flag
  let a := Function.update data 4 [true]
  obtain ⟨t,b,r⟩ := NetworkCertificate.consumeField_executes NetworkRecognition.matrix a 20 3
    (by decide) (by decide) (by decide) (by decide) (by decide) matrix suffix true []
    (by simp [a,source]) (by simp [a]) (by simp [a,e5]) (by simp [a,e3])
  let c := Function.update (Function.update a 20 suffix) 3
    ((Encoding.array (Encoding.array Encoding.natural)).encode matrix)
  have clear := clearExternal_executes c 4
  rw [show c 4=[true] by simp [c,a],List.length_singleton] at clear
  let d := Function.update c 4 []
  have count := copyExternal_executes d 22 6 (by decide)
  rw [show d 22=data 22 by simp [d,c,a],show d 6=[] by simp [d,c,a,e6],List.append_nil] at count
  have final : Function.update d 6 (data 22)=preparedRound data matrix suffix := by
    funext i
    fin_cases i <;> simp [preparedRound,d,c,a,e4]
  rw [final] at count
  refine ⟨_,?_,flag.sequence (r.sequence (clear.sequence count))⟩
  have a20 : a 20=data 20 := by simp [a]
  rw [a20] at b
  dsimp only [prepareRoundBudget]
  omega
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.RealizabilityCall
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def copyField (i : Fin 30) : Routine 128 := ofProgram (ListPrograms.copyProgram 127 (context i) 0 2)
theorem copyField_executes (data : Fin 30→List Bool) (i : Fin 30) (input : List Bool) :
    Executes (copyField i) (Function.update (file data) 0 input) (5*(data i).length+2)
      (Function.update (file data) 0 (data i++input)) := by
  have a : context i≠0 := by intro same;have:=congrArg Fin.val same;change 100+i.val=0 at this;omega
  have b : context i≠2 := by intro same;have:=congrArg Fin.val same;change 100+i.val=2 at this;omega
  let start := Function.update (file data) 0 input
  have run := copy_executes 127 (context i) 0 2 a b (by decide) start (by simp [start,file])
  have sourceAt : start (context i)=data i := by simp [start,a]
  have outputAt : start 0=input := by simp [start]
  rw [sourceAt,outputAt] at run
  change Executes (copyField i) start (5*(data i).length+2)
    (Function.update start 0 (data i++input)) at run
  simpa only [start,Function.update_idem] using run
def encodedInput (data : Fin 30→List Bool) : List Bool := data 0++data 1++data 2++data 3
def copyInputs : Routine 128 := sequence (copyField 3)
  (sequence (copyField 2) (sequence (copyField 1) (copyField 0)))
theorem copyInputs_executes (data : Fin 30→List Bool) :
    Executes copyInputs (file data) (5*(encodedInput data).length+11)
      (Function.update (file data) 0 (encodedInput data)) := by
  have r0 := copyField_executes data 3 []
  have empty : file data 0=[] := by simp [file]
  have startEq : Function.update (file data) (0:Fin 130) []=file data := by
    rw [←empty,Function.update_eq_self]
  rw [startEq,List.append_nil] at r0
  have r1 := copyField_executes data 2 (data 3)
  have r2 := copyField_executes data 1 (data 2++data 3)
  have r3 := copyField_executes data 0 (data 1++(data 2++data 3))
  have r3final : Executes (copyField 0)
      (Function.update (file data) 0 (data 1++(data 2++data 3))) (5*(data 0).length+2)
      (Function.update (file data) 0 (encodedInput data)) := by
    simpa only [encodedInput,List.append_assoc] using r3
  have combined : Executes copyInputs (file data)
      (5*(data 3).length+2+1+(5*(data 2).length+2+1+
        (5*(data 1).length+2+1+(5*(data 0).length+2))))
      (Function.update (file data) 0 (encodedInput data)) := r0.sequence (r1.sequence (r2.sequence r3final))
  have time : 5*(data 3).length+2+1+(5*(data 2).length+2+1+
        (5*(data 1).length+2+1+(5*(data 0).length+2)))=5*(encodedInput data).length+11 := by
    simp only [encodedInput,List.length_append];omega
  simpa only [time] using combined
end Counting.StackMachine.RealizabilityCall
end


