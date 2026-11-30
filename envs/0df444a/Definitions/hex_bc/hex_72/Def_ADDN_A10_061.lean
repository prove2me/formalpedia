-- Prove2me | Definitions.hex_bc.hex_72.Def_ADDN_A10_061
-- name    : ADDN_A10_061
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:47.472365+00:00
-- url     : https://prove2.me/theorems/bc7249d3-ce6a-545d-b7d6-36afc93e3bb8
-- title:
--   ADDN library part A10_061
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.NetworkVistaReceiverRead`, `Counting.NetworkVistaReceiverCollect`, `Counting.StackRealizabilityCallIsolated`, `Counting.StackRealizabilityVistaSecond`, `Counting.StackRealizabilityVistaDifferent`, `Counting.StackRealizabilityOrderFields`, `Counting.StackRealizabilityWitnessFields`, `Counting.NetworkVistaRunTime`, `Counting.NetworkVistaRunFinish` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A09_053`, `Definitions.Def_ADDN_A04_058`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_8a.hex_e8.Def_ADDN_A09_053
import Definitions.hex_10.hex_62.Def_ADDN_A04_058
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def ownSource : Fin 3 → Fin 30 := ![1,2,3]
def ownTarget : Fin 3 → Fin 30 := ![8,10,9]
def ownReadRoles (which : Fin 3) : Fin 21 ↪ Fin 130 where
  toFun i := ![0,115,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
    context (ownSource which),104,context (ownTarget which),20] i
  inj' := by fin_cases which <;> decide
def readOwn {α : Type} {codec : Encoding.Codec α} (which : Fin 3)
    (parser : VerifiedParser 15 0 1 2 α codec) : Routine 128 :=
  relocate (Reader.arrayRead parser) (ownReadRoles which)
theorem readOwn_executes {α : Type} {codec : Encoding.Codec α} (which : Fin 3)
    (parser : VerifiedParser 15 0 1 2 α codec) (data : Fin 30→List Bool)
    (accepted : Bool) (tail : List Bool) (status : data 15=accepted::tail)
    (vacant : data (ownTarget which)=[]) (values : List α) (index : Fin values.length)
    (source : data (ownSource which)=(Encoding.list codec).encode values)
    (position : (data 4).length=index.val) :
    ∃ time ≤ (2*(data 4).length+3)*Complexity.polynomial parser.coefficient parser.exponent
        (data (ownSource which)).length+200*((data (ownSource which)).length+1)^2+8*(data 4).length+30,
      Executes (readOwn which parser) (file data) time
        (file (Function.update data (ownTarget which) (codec.encode values[index]))) := by
  let localStore := file data ∘ ownReadRoles which
  have sourceAt : localStore 17=data (ownSource which) := by simp [localStore,ownReadRoles]
  have indexAt : localStore 18=data 4 := by simp [localStore,ownReadRoles,file]
  obtain ⟨time,bound,run⟩ := Reader.arrayRead_get parser localStore accepted tail
    (by simp [localStore,ownReadRoles,file,status])
    (by intro r different;fin_cases r <;> simp_all [localStore,Reader.parserRoles,ownReadRoles,file])
    (by simp [localStore,ownReadRoles,vacant]) (by simp [localStore,ownReadRoles,file])
    values index [] (by simp [sourceAt,source]) (by simpa only [indexAt] using position)
  rw [sourceAt,indexAt] at bound
  have wide := relocate_executes (Reader.arrayRead parser) (ownReadRoles which) (file data) time _ run
  rw [relocatedStore_update,relocatedStore_original] at wide
  have target : ownReadRoles which 19=context (ownTarget which) := by simp [ownReadRoles]
  rw [target,file_update] at wide
  exact ⟨time,bound,wide⟩
def readLeader : Routine 128 := readOwn 0 DagParser.boolean
def readVista : Routine 128 := readOwn 1 DagParser.vista
def readRow : Routine 128 := readOwn 2 NetworkRecognition.row
def readFields : Routine 128 := sequence readLeader (sequence readVista readRow)
def fieldsData (data : Fin 30→List Bool) (leader : Bool) (vista : Executable.Vista) (row : Array Nat) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update data 8 (Encoding.boolean.encode leader))
    10 (Encoding.vista.encode vista)) 9 ((Encoding.array Encoding.natural).encode row)
theorem readFields_executes (data : Fin 30→List Bool) (n : Nat)
    (leaders : Fin n→Bool) (views : Fin n→Executable.Vista) (rows : Fin n→Array Nat) (index : Fin n)
    (status : data 15=[true]) (e8 : data 8=[]) (e9 : data 9=[]) (e10 : data 10=[])
    (leaderInput : data 1=(Encoding.array Encoding.boolean).encode (Array.ofFn leaders))
    (viewInput : data 2=(Encoding.array Encoding.vista).encode (Array.ofFn views))
    (rowInput : data 3=(Encoding.array (Encoding.array Encoding.natural)).encode (Array.ofFn rows))
    (position : (data 4).length=index.val) :
    ∃ time ≤ 100000*((data 1).length+(data 2).length+(data 3).length+(data 4).length+1)^6,
      Executes readFields (file data) time (file (fieldsData data (leaders index) (views index) (rows index))) := by
  obtain ⟨t0,b0,r0⟩ := readOwn_executes 0 DagParser.boolean data true [] status e8
    (List.ofFn leaders) ⟨index.val,by simp⟩ (by simpa [ownSource,Encoding.array,Encoding.transport,Array.toList_ofFn] using leaderInput) position
  simp only [ownTarget,Fin.getElem_fin,List.getElem_ofFn,Fin.eta] at r0
  let a := Function.update data 8 (Encoding.boolean.encode (leaders index))
  obtain ⟨t1,b1,r1⟩ := readOwn_executes 1 DagParser.vista a true [] (by simp [a,status]) (by simp [a,ownTarget,e10])
    (List.ofFn views) ⟨index.val,by simp⟩ (by simpa [a,ownSource,Encoding.array,Encoding.transport,Array.toList_ofFn] using viewInput) (by simpa [a] using position)
  simp only [ownTarget,Fin.getElem_fin,List.getElem_ofFn,Fin.eta] at r1
  let b := Function.update a 10 (Encoding.vista.encode (views index))
  obtain ⟨t2,b2,r2⟩ := readOwn_executes 2 NetworkRecognition.row b true [] (by simp [b,a,status]) (by simp [b,a,ownTarget,e9])
    (List.ofFn rows) ⟨index.val,by simp⟩ (by simpa [b,a,ownSource,Encoding.array,Encoding.transport,Array.toList_ofFn] using rowInput) (by simpa [b,a] using position)
  simp only [ownTarget,Fin.getElem_fin,List.getElem_ofFn,Fin.eta] at r2
  have joined := r0.sequence (r1.sequence r2)
  refine ⟨t0+1+(t1+1+t2),?_,joined⟩
  let S := (data 1).length+(data 2).length+(data 3).length+(data 4).length+1
  have s0 : (data 1).length+1≤ S := by dsimp [S];omega
  have s1 : (data 2).length+1≤ S := by dsimp [S];omega
  have s2 : (data 3).length+1≤ S := by dsimp [S];omega
  have factor : 2*(data 4).length+3≤3*S := by dsimp [S];omega
  have linear : S≤ S^6 := Nat.le_self_pow (by decide) _
  have power2 : S^2≤ S^6 := Nat.pow_le_pow_right (by dsimp [S];omega) (by decide)
  have power5 : S^5≤ S^6 := Nat.pow_le_pow_right (by dsimp [S];omega) (by decide)
  have common (L C k : Nat) (size:L+1≤ S) (coefficient:C≤4000) (exponent:k≤5) :
      (2*(data 4).length+3)*Complexity.polynomial C k L+200*(L+1)^2+8*(data 4).length+30≤
        16000*S^6 := by
    have pk : (L+1)^k≤ S^5 := (Nat.pow_le_pow_left size k).trans (Nat.pow_le_pow_right (by dsimp [S];omega) exponent)
    have sq : (L+1)^2≤ S^6 := (Nat.pow_le_pow_left size 2).trans power2
    have p : (2*(data 4).length+3)*(C*(L+1)^k)≤3*S*(4000*S^5) := by gcongr
    have mul : 3*S*(4000*S^5)=12000*S^6 := by ring
    rw [mul] at p
    have indexBound : (data 4).length+1≤ S := by dsimp [S];omega
    unfold Complexity.polynomial
    nlinarith
  have cost0 := b0.trans (common _ _ _ s0 (by decide) (by decide))
  have cost1 := b1.trans (by simpa [a,ownSource] using common _ DagParser.vista.coefficient DagParser.vista.exponent s1 (by decide) (by decide))
  have cost2 := b2.trans (by simpa [b,a,ownSource] using common _ NetworkRecognition.row.coefficient NetworkRecognition.row.exponent s2 (by decide) (by decide))
  change _≤100000*S^6
  nlinarith
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def degreeRoles : Fin 22 ↪ Fin 130 where
  toFun i := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,111,20,109] i
  inj' := by decide
def ownDegree : Routine 128 := relocate rowTotal degreeRoles
theorem ownDegree_executes (data : Fin 30→List Bool) (row : Array Nat)
    (source : data 9=(Encoding.array Encoding.natural).encode row) (e11 : data 11=[]) :
    ∃ time ≤ 2100*((data 9).length+1)^3,
      Executes ownDegree (file data) time (file (Function.update data 11 row.toList.sum.bits)) := by
  let localStore := file data ∘ degreeRoles
  obtain ⟨time,bound,run⟩ := rowTotal_executes localStore row (by simp [localStore,degreeRoles,file,source])
    (by intro r different;fin_cases r <;> simp_all [localStore,degreeRoles,file])
  have inputAt : localStore 21=data 9 := by simp [localStore,degreeRoles,file]
  rw [inputAt] at bound
  have wide := relocate_executes rowTotal degreeRoles (file data) time _ run
  rw [relocatedStore_update,relocatedStore_original] at wide
  change Executes ownDegree (file data) time (Function.update (file data) (context 11) row.toList.sum.bits) at wide
  rw [file_update] at wide
  exact ⟨time,bound,wide⟩
def collectRoles : Fin 40 ↪ Fin 130 where
  toFun i := ![0,115,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,104,24,25,26,112,
    28,29,30,31,32,33,34,35,36,102,103,39] i
  inj' := by decide
def incoming : Routine 128 := relocate collectPreserving collectRoles
theorem incoming_executes (data : Fin 30→List Bool) (n : Nat)
    (graph : Simulation.RoundGraph) (views : Fin n→Executable.Vista) (receiver : Fin n)
    (status : data 15=[true]) (e12 : data 12=[])
    (shape : Encoding.matrixShape n graph=true)
    (viewInput : data 2=(Encoding.array Encoding.vista).encode (Array.ofFn views))
    (rowInput : data 3=(Encoding.array (Encoding.array Encoding.natural)).encode graph)
    (position : (data 4).length=receiver.val) :
    ∃ time ≤ Complexity.polynomial 26000 5 ((data 2).length+(data 3).length+(data 4).length+n),
      Executes incoming (file data) time (file (Function.update data 12
        ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
          (Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver)))) := by
  let localStore := file data ∘ collectRoles
  have empty : SenderEmpty localStore := by
    constructor
    · intro r small different
      fin_cases r <;> simp_all [localStore,collectRoles,file]
    · intro r low high
      fin_cases r <;> simp_all [localStore,collectRoles,file]
  obtain ⟨time,bound,run⟩ := collectPreserving_actual localStore true []
    (by simp [localStore,collectRoles,file,status]) empty
    (by simp [localStore,collectRoles,file]) (by simp [localStore,collectRoles,file])
    (by simp [localStore,collectRoles,file]) (by simp [localStore,collectRoles,file])
    (by simp [localStore,collectRoles,file]) n graph views receiver shape
    (by simp [localStore,collectRoles,file,viewInput]) (by simp [localStore,collectRoles,file,rowInput])
    (by simpa [localStore,collectRoles,file] using position)
  have s37 : localStore 37=data 2 := by simp [localStore,collectRoles,file]
  have s38 : localStore 38=data 3 := by simp [localStore,collectRoles,file]
  have s23 : localStore 23=data 4 := by simp [localStore,collectRoles,file]
  rw [s37,s38,s23] at bound
  have wide := relocate_executes collectPreserving collectRoles (file data) time _ run
  rw [relocatedStore_update,relocatedStore_original] at wide
  change Executes incoming (file data) time (Function.update (file data) (context 12) _) at wide
  rw [file_update] at wide
  exact ⟨time,bound,wide⟩
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.RealizabilityCall
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def runVerifier : Routine 128 := mapRegisters localRoles (isolate RealizabilityCheck.totalVerifier)
theorem runVerifier_executes (data : Fin 30→List Bool) (input : List Bool) :
    ∃ time ≤ 101*(Complexity.polynomial RealizabilityCheck.verifierCoefficient 25 input.length+input.length+3),
      Executes runVerifier (Function.update (file data) 0 input) time
        (Function.update (file data) 1 [RealizabilityCheck.encodedVerifier input]) := by
  obtain ⟨time,bound,run⟩ := isolate_executes RealizabilityCheck.totalVerifier _ _
    RealizabilityCheck.verifier_computes input
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame (isolate RealizabilityCheck.totalVerifier) localRoles
    (Function.update (file data) 0 input)
    (Function.update (file data) 1 [RealizabilityCheck.encodedVerifier input])
    (inputStore 98 input) (outputStore 98 [RealizabilityCheck.encodedVerifier input]) time _ _ _ run
  · funext i
    by_cases same:i=0
    · subst i;simp [localRoles,inputStore]
    · have different : localRoles i≠0 := by
        intro equal;apply same;exact Fin.ext (congrArg (fun r:Fin 130=>r.val) equal)
      simp [different,inputStore,same]
  · intro i
    by_cases same:i=1
    · subst i;simp [localRoles,outputStore]
    · have different : localRoles i≠1 := by
        intro equal;apply same;exact Fin.ext (congrArg (fun r:Fin 130=>r.val) equal)
      simp [different,outputStore,same]
  · intro i outside
    have a:i≠0 := by intro same;subst i;exact outside 0 rfl
    have b:i≠1 := by intro same;subst i;exact outside 1 rfl
    simp [a,b]
end Counting.StackMachine.RealizabilityCall
end
section
namespace Counting.StackMachine.VistaComplement
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def secondFields : Routine 128 := sequence (clearExternal 1)
  (sequence (clearExternal 3) (sequence (copyExternal 7 1) (copyExternal 6 3)))
def secondFieldsData (data : Fin 30→List Bool) : Fin 30→List Bool :=
  Function.update (Function.update data 1 (data 7)) 3 (data 6)
theorem secondFields_executes (data : Fin 30→List Bool) :
    Executes secondFields (file data)
      ((data 1).length+(data 3).length+5*(data 7).length+5*(data 6).length+9)
      (file (secondFieldsData data)) := by
  have a := clearExternal_executes data 1
  have b := clearExternal_executes (Function.update data 1 []) 3
  have c := copyExternal_executes (Function.update (Function.update data 1 []) 3 []) 7 1 (by decide)
  have d := copyExternal_executes
    (Function.update (Function.update (Function.update data 1 []) 3 []) 1 (data 7)) 6 3 (by decide)
  simp only [Function.update_of_ne (show (7:Fin 30)≠3 by decide),
    Function.update_of_ne (show (7:Fin 30)≠1 by decide),Function.update_self,
    Function.update_of_ne (show (1:Fin 30)≠3 by decide),List.append_nil] at c
  simp only [Function.update_of_ne (show (6:Fin 30)≠1 by decide),
    Function.update_of_ne (show (6:Fin 30)≠3 by decide),
    Function.update_of_ne (show (3:Fin 30)≠1 by decide),Function.update_self,List.append_nil] at d
  have run := a.sequence (b.sequence (c.sequence d))
  have timeEq : (data 1).length+1+1+
      ((Function.update data 1 [] 3).length+1+1+(5*(data 7).length+2+1+(5*(data 6).length+2)))=
      (data 1).length+(data 3).length+5*(data 7).length+5*(data 6).length+9 := by
    simp only [Function.update_of_ne (show (3:Fin 30)≠1 by decide)]
    omega
  rw [timeEq] at run
  have final : Function.update (Function.update (Function.update (Function.update data 1 []) 3 [])
      1 (data 7)) 3 (data 6)=secondFieldsData data := by
    funext i
    by_cases i=1 <;> by_cases i=3 <;> simp_all [secondFieldsData]
  rw [final] at run
  exact run
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.VistaComplement
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def orderRoles : Fin 6 ↪ Fin 130 := ⟨![103,106,104,0,1,2],by decide⟩
def ordersDifferent : Routine 128 := DagValidation.distinctGuard 124 orderRoles
theorem ordersDifferent_executes (data : Fin 30→List Bool) (accepted : Bool) (tail : List Bool)
    (status : data 4=accepted::tail) :
    ∃ time ≤ 6*((data 3).length+(data 6).length)+18,
      Executes ordersDifferent (file data) time
        (file (Function.update data 4 ((accepted && !decide (data 3=data 6))::tail))) := by
  have run := DagValidation.distinctGuard_executes 124 orderRoles (file data) accepted tail
    (by simpa [orderRoles,file] using status) (by simp [orderRoles,file])
    (by simp [orderRoles,file]) (by simp [orderRoles,file])
  have cost := Compare.preservingCost_le (data 3) (data 6)
  have a : file data (orderRoles 0)=data 3 := by simp [orderRoles,file]
  have b : file data (orderRoles 1)=data 6 := by simp [orderRoles,file]
  rw [a,b] at run
  change Executes ordersDifferent (file data) (Compare.preservingCost (data 3) (data 6)+7)
    (Function.update (file data) (context 4) ((accepted && !decide (data 3=data 6))::tail)) at run
  rw [file_update] at run
  exact ⟨_,by omega,run⟩
theorem canonical_orders_different (first second : Nat) :
    (!decide (Encoding.natural.encode first=Encoding.natural.encode second))=(first != second) := by
  by_cases same : first=second
  · subst second; simp
  · have different := Encoding.natural.injective.ne same
    simp [same,different]
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.VistaComplement
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def orderFields (orderField countsField : Fin 30) : Routine 128 :=
  sequence (readField DagParser.natural orderField) (readField DagParser.naturals countsField)
def orderFieldsData (data : Fin 30→List Bool) (orderField countsField : Fin 30)
    (order : Nat) (values : List Nat) (suffix : List Bool) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (Function.update data 5
    ((Encoding.list Encoding.natural).encode values++suffix)) orderField (Encoding.natural.encode order))
      5 suffix) countsField ((Encoding.list Encoding.natural).encode values)
theorem orderFields_executes (data : Fin 30→List Bool) (orderField countsField : Fin 30)
    (orderSource : orderField≠5) (orderStatus : orderField≠4)
    (countsSource : countsField≠5) (countsStatus : countsField≠4) (distinct : countsField≠orderField)
    (order : Nat) (values : List Nat) (suffix : List Bool) (accepted : Bool) (tail : List Bool)
    (status : data 4=accepted::tail) (source : data 5=Encoding.orderWitness.encode (order,values)++suffix)
    (emptyOrder : data orderField=[]) (emptyCounts : data countsField=[]) :
    ∃ time ≤ 8100*((data 5).length+1)^4,
      Executes (orderFields orderField countsField) (file data) time
        (file (orderFieldsData data orderField countsField order values suffix)) := by
  obtain ⟨t0,b0,r0⟩ := readField_executes DagParser.natural data orderField orderSource orderStatus
    order ((Encoding.list Encoding.natural).encode values++suffix) accepted tail
      (by simpa only [Encoding.orderWitness,Encoding.product,List.append_assoc] using source) status emptyOrder
  let middle := Function.update (Function.update data 5 ((Encoding.list Encoding.natural).encode values++suffix))
    orderField (Encoding.natural.encode order)
  obtain ⟨t1,b1,r1⟩ := readField_executes DagParser.naturals middle countsField countsSource countsStatus
    values suffix accepted tail (by simp [middle,Ne.symm orderSource])
      (by simp [middle,Ne.symm orderStatus,status]) (by simp [middle,distinct,countsSource,emptyCounts])
  let L := (data 5).length
  have lengths : L=(Encoding.natural.encode order).length+
      ((Encoding.list Encoding.natural).encode values).length+suffix.length := by
    rw [show L=(data 5).length by rfl,source]
    simp only [Encoding.orderWitness,Encoding.product,List.length_append]
  have firstCost := fieldReaderCost_le DagParser.natural.coefficient DagParser.natural.exponent
    (data 5).length (Encoding.natural.encode order).length L naturalParser_coefficient naturalParser_degree
      (by rfl) (by omega)
  have secondCost := fieldReaderCost_le DagParser.naturals.coefficient DagParser.naturals.exponent
    (middle 5).length ((Encoding.list Encoding.natural).encode values).length L
      naturalsParser_coefficient naturalsParser_degree
      (by simp only [middle,Function.update_of_ne (Ne.symm orderSource),Function.update_self,List.length_append];omega)
      (by omega)
  have bound0 := b0.trans firstCost
  have bound1 := b1.trans secondCost
  have one : 1 ≤ (L+1)^4 := Nat.one_le_pow _ _ (by omega)
  refine ⟨_,?_,r0.sequence r1⟩
  change t0+1+t1 ≤ 8100*(L+1)^4
  omega
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.VistaComplement
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
def witnessFields : Routine 128 := sequence (orderFields 3 1) (orderFields 6 7)
def witnessFieldsData (data : Fin 30→List Bool) (first second : Nat) (a b : List Nat) : Fin 30→List Bool :=
  orderFieldsData (orderFieldsData data 3 1 first a (Encoding.orderWitness.encode (second,b))) 6 7 second b []
theorem witnessFields_executes (data : Fin 30→List Bool) (first second : Nat) (a b : List Nat)
    (accepted : Bool) (tail : List Bool) (status : data 4=accepted::tail)
    (source : data 5=Encoding.twoOrderWitness.encode ((first,a),(second,b)))
    (emptyFirst : data 3=[]) (emptyA : data 1=[]) (emptySecond : data 6=[]) (emptyB : data 7=[]) :
    ∃ time ≤ 16300*((Encoding.twoOrderWitness.encode ((first,a),(second,b))).length+1)^4,
      Executes witnessFields (file data) time (file (witnessFieldsData data first second a b)) := by
  obtain ⟨t0,b0,r0⟩ := orderFields_executes data 3 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    first a (Encoding.orderWitness.encode (second,b)) accepted tail status source emptyFirst emptyA
  let middle := orderFieldsData data 3 1 first a (Encoding.orderWitness.encode (second,b))
  obtain ⟨t1,b1,r1⟩ := orderFields_executes middle 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
    second b [] accepted tail (by simp [middle,orderFieldsData,status])
      (by simp [middle,orderFieldsData]) (by simp [middle,orderFieldsData,emptySecond])
      (by simp [middle,orderFieldsData,emptyB])
  let L := (Encoding.twoOrderWitness.encode ((first,a),(second,b))).length
  have small : (middle 5).length ≤ L := by
    simp only [middle,orderFieldsData,Function.update_of_ne (show (5:Fin 30)≠1 by decide),Function.update_self]
    change _ ≤ (Encoding.orderWitness.encode (first,a)++Encoding.orderWitness.encode (second,b)).length
    rw [List.length_append];omega
  rw [source] at b0
  change t0 ≤ 8100*(L+1)^4 at b0
  have bound1 : t1 ≤ 8100*(L+1)^4 := b1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 4))
  have one : 1 ≤ (L+1)^4 := Nat.one_le_pow _ _ (by omega)
  refine ⟨_,?_,r0.sequence r1⟩
  change t0+1+t1 ≤ 16300*(L+1)^4
  omega
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
def reverseExternal (source target : Fin 30) : Routine 128 :=
  ofProgram (ListPrograms.reverseProgram 128 (context source) (context target))
theorem reverseExternal_executes (data : Fin 30→List Bool) (source target : Fin 30)
    (different : source≠target) :
    Executes (reverseExternal source target) (file data) (2*(data source).length+1)
      (file (Function.update (Function.update data source []) target ((data source).reverse++data target))) := by
  have run := reverse_executes 128 (context source) (context target)
    (fun equal=>different (context.injective equal)) (file data)
  rw [file_context,file_context,file_update,file_update] at run
  exact run
def incrementTime : Routine 128 := sequence (ofProgram (unframeProgram 127 100 124 125))
  (sequence (DagValidation.incrementRoutine 127 126 124 125) (frameRoutine 127 124 100 125))
theorem incrementTime_executes (data : Fin 30→List Bool) (time : Nat)
    (encoded : data 0=Encoding.natural.encode time)
    (e24 : data 24=[]) (e25 : data 25=[]) (e26 : data 26=[]) :
    ∃ steps ≤ 20*((data 0).length+1), Executes incrementTime (file data) steps
      (file (Function.update data 0 (Encoding.natural.encode (time+1)))) := by
  have first := unframe_canonical_executes 127 (context 0) (context 24) (context 25)
    (by decide) (by decide) (by decide) (file data) time.bits []
    (by simp [encoded,Encoding.natural]) (by simp [e25])
  rw [file_context,e24,List.append_nil,file_update,file_update] at first
  let a := Function.update (Function.update data 0 []) 24 time.bits
  obtain ⟨s,b,r⟩ := DagValidation.increment_natural 127 (context 26) (context 24) (context 25)
    (by decide) (by decide) (by decide) (file a)
    (by simp [a,e26]) (by simp [a,e25]) time (by simp [a])
  rw [file_update] at r
  let next := Function.update a 24 (time+1).bits
  have last := frame_executes_updates 127 (context 24) (context 0) (context 25)
    (by decide) (by decide) (by decide) (file next) (by simp [next,a,e25])
  rw [file_context,file_context,file_update,file_update] at last
  have input : next 24=(time+1).bits := by simp [next]
  have output : next 0=[] := by simp [next,a]
  rw [input,output,List.append_nil] at last
  have final : Function.update (Function.update next 24 []) 0 (Encoding.frame (time+1).bits)=
      Function.update data 0 (Encoding.natural.encode (time+1)) := by
    funext r
    by_cases n0:r=0 <;> by_cases n24:r=24 <;> simp [next,a,n0,n24,e24,Encoding.natural]
  rw [final] at last
  refine ⟨_,?_,first.sequence (r.sequence last)⟩
  have succBound : (time+1).size≤ time.size+1 := by
    simpa only [Machine.increment_bits,Encoding.bits_length] using DagValidation.increment_length_le time.bits
  rw [encoded,Encoding.natural_length]
  simp only [Encoding.bits_length]
  omega
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def finishRound : Routine 128 := sequence (clearExternal 2)
  (sequence (reverseExternal 5 2) (sequence (copyExternal 23 2)
    (sequence (clearExternal 4) (sequence incrementTime (clearExternal 3)))))
def finishedRound (data : Fin 30→List Bool) (round : Nat) (views : List Executable.Vista) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (Function.update (Function.update data
    2 ((Encoding.list Encoding.vista).encode views)) 5 []) 4 [])
    0 (Encoding.natural.encode (round+1))) 3 []
theorem finishRound_executes (data : Fin 30→List Bool) (round : Nat) (views : List Executable.Vista)
    (clock : data 0=Encoding.natural.encode round)
    (reversed : data 5=(Encoding.sequence Encoding.vista views).reverse)
    (header : data 23=Encoding.natural.encode views.length)
    (e24 : data 24=[]) (e25 : data 25=[]) (e26 : data 26=[])
    (bound : Nat) (bounded : ∀ r,(data r).length≤ bound) :
    ∃ time ≤ 40*(bound+1), Executes finishRound (file data) time (file (finishedRound data round views)) := by
  have first := clearExternal_executes data 2
  let a := Function.update data 2 []
  have second := reverseExternal_executes a 5 2 (by decide)
  have a5 : a 5=data 5 := by simp [a]
  have a2 : a 2=[] := by simp [a]
  rw [a5,a2,reversed,List.reverse_reverse,List.append_nil,List.length_reverse] at second
  let b := Function.update (Function.update a 5 []) 2 (Encoding.sequence Encoding.vista views)
  have third := copyExternal_executes b 23 2 (by decide)
  have b23 : b 23=data 23 := by simp [b,a]
  have b2 : b 2=Encoding.sequence Encoding.vista views := by simp [b]
  rw [b23,b2,header] at third
  let c := Function.update b 2 ((Encoding.list Encoding.vista).encode views)
  have fourth := clearExternal_executes c 4
  have c4 : c 4=data 4 := by simp [c,b,a]
  rw [c4] at fourth
  let d := Function.update c 4 []
  obtain ⟨ti,bi,ri⟩ := incrementTime_executes d round
    (by simp [d,c,b,a,clock]) (by simp [d,c,b,a,e24])
    (by simp [d,c,b,a,e25]) (by simp [d,c,b,a,e26])
  let e := Function.update d 0 (Encoding.natural.encode (round+1))
  have last := clearExternal_executes e 3
  have e3 : e 3=data 3 := by simp [e,d,c,b,a]
  rw [e3] at last
  have final : Function.update e 3 []=finishedRound data round views := by
    funext r
    fin_cases r <;> simp [finishedRound,e,d,c,b,a]
  rw [final] at last
  refine ⟨_,?_,first.sequence (second.sequence (third.sequence (fourth.sequence (ri.sequence last))))⟩
  have b0 := bounded 0
  have b2 := bounded 2
  have b3 := bounded 3
  have b4 := bounded 4
  have b5 := bounded 5
  have b23 := bounded 23
  rw [reversed,List.length_reverse] at b5
  rw [header] at b23
  have d0 : d 0=data 0 := by simp [d,c,b,a]
  rw [d0] at bi
  omega
end Counting.StackMachine.NetworkVista.Run
end


