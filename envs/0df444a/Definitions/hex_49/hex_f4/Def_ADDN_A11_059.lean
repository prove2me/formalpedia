-- Prove2me | Definitions.hex_49.hex_f4.Def_ADDN_A11_059
-- name    : ADDN_A11_059
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:55:38.008123+00:00
-- url     : https://prove2.me/theorems/49f43787-fadf-5c16-9b55-d3d0605a7986
-- title:
--   ADDN library part A11_059
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.NetworkVistaRunOutput`, `Counting.StackRealizabilityCall`, `Counting.StackRealizabilityCallSpec`, `Counting.StackRealizabilityVistaChecks`, `Counting.StackNetworkCertificateItem` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A10_056`, `Definitions.Def_ADDN_A10_061`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_39.hex_7f.Def_ADDN_A10_056
import Definitions.hex_bc.hex_72.Def_ADDN_A10_061

section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 200000
def finish : Routine 128 := isolate (move 127 (context 2) 1 0)
theorem finish_executes (data : Fin 30→List Bool) (capacity : Nat)
    (bounded : ∀ r,(data r).length ≤ capacity) :
    ∃ time ≤ 140*(capacity+2),
      Executes finish (file data) time (outputStore 128 (data 2)) := by
  have moving := move_executes 127 (context 2) (1:Fin 130) 0
    (by decide) (by decide) (by decide) (file data) (by simp [file])
  rw [file_context,show file data 1=[] by simp [file],List.append_nil] at moving
  let moved := Function.update (Function.update (file data) 1 (data 2)) (context 2) []
  have movedBound : ∀ r,(moved r).length ≤ capacity := by
    intro r
    by_cases target : r=context 2
    · subst r;simp [moved]
    by_cases output : r=1
    · subst r;simpa [moved,context] using bounded 2
    simp only [moved,Function.update_of_ne target,Function.update_of_ne output]
    unfold file
    split
    · exact bounded _
    · simp
  obtain ⟨time,bound,clearing⟩ := clearRegisters_executes (workRegisters 128) moved capacity movedBound
  have final : clearedStore (workRegisters 128) moved=outputStore 128 (data 2) := by
    funext r
    by_cases output : r=1
    · subst r;simp [clearedStore,workRegisters,moved,outputStore,context]
    · simp [clearedStore,workRegisters,outputStore,output]
  rw [final] at clearing
  have count : (workRegisters 128).length ≤ 130 := by
    exact (List.length_filter_le _ _).trans_eq (by simp)
  have bound' := bound.trans (Nat.mul_le_mul_right (capacity+2) count)
  refine ⟨_,?_,moving.sequence clearing⟩
  have source := bounded 2
  nlinarith
theorem finish_state_executes (input : Simulation.Input) :
    ∃ time ≤ 141000*((Encoding.networkInput.encode input).length+1)^6,
      Executes finish (file (stateData input input.rounds.size [])) time
        (outputStore 128 ((Encoding.array Encoding.vista).encode (Encoding.rawInputVistas input))) := by
  obtain ⟨time,bound,run⟩ := finish_executes (stateData input input.rounds.size []) (stateCapacity input)
    (stateData_bounded input input.rounds.size [] (by omega) (by simp))
  have final : stateData input input.rounds.size [] 2=
      (Encoding.array Encoding.vista).encode (Encoding.rawInputVistas input) := rfl
  rw [final] at run
  refine ⟨time,?_,run⟩
  have positive : 1≤((Encoding.networkInput.encode input).length+1)^6 := Nat.one_le_pow' _ _
  dsimp only [stateCapacity] at bound
  nlinarith
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.RealizabilityCall
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
def check : Routine 128 := sequence copyInputs
  (sequence runVerifier (sequence (ofProgram (ListPrograms.reverseProgram 128 1 104))
    (ofProgram (combineFlagsProgram 128 104))))
def coefficient : Nat := 101*RealizabilityCheck.verifierCoefficient+500
theorem check_executes (data : Fin 30→List Bool) (accepted : Bool) (tail : List Bool)
    (status : data 4=accepted::tail) :
    ∃ time ≤ Complexity.polynomial coefficient 25 (encodedInput data).length,
      Executes check (file data) time
        (file (Function.update data 4 ((accepted && RealizabilityCheck.encodedVerifier (encodedInput data))::tail))) := by
  have copying := copyInputs_executes data
  obtain ⟨time,bound,verification⟩ := runVerifier_executes data (encodedInput data)
  let answer := RealizabilityCheck.encodedVerifier (encodedInput data)
  let verified := Function.update (file data) 1 [answer]
  have moving := reverse_executes 128 (1:Fin 130) 104 (by decide) verified
  have sourceAt : verified 1=[answer] := by simp [verified]
  have targetAt : verified 104=accepted::tail := by simpa [verified,file] using status
  rw [sourceAt,targetAt,List.length_singleton,List.reverse_singleton,List.singleton_append] at moving
  let appended := Function.update (file data) 104 (answer::accepted::tail)
  have moved : Function.update (Function.update verified 1 []) 104 (answer::accepted::tail)=appended := by
    funext i
    by_cases a:i=1 <;> by_cases b:i=104 <;> simp_all [verified,appended,file]
  rw [moved] at moving
  have joining := combineFlags_executes 128 (104:Fin 130) appended accepted answer tail (by simp [appended])
  have final : Function.update appended 104 ((accepted && answer)::tail)=
      file (Function.update data 4 ((accepted && answer)::tail)) := by
    simp only [appended,Function.update_idem]
    exact file_update data 4 _
  rw [final] at joining
  refine ⟨_,?_,copying.sequence (verification.sequence (moving.sequence joining))⟩
  let L := (encodedInput data).length
  let B := L+1
  change time ≤ 101*(RealizabilityCheck.verifierCoefficient*B^25+L+3) at bound
  have linear : B ≤ B^25 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ B^25 := Nat.one_le_pow _ _ (by dsimp only [B];omega)
  change 5*L+11+1+(time+1+(3+1+3)) ≤ (101*RealizabilityCheck.verifierCoefficient+500)*B^25
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at bound ⊢
  have base : B=L+1 := rfl
  omega
end Counting.StackMachine.RealizabilityCall
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCall
open Routine
theorem encodedInput_fields (data : Fin 30→List Bool) (vista : Executable.Vista)
    (values : List Nat) (ell order : Nat)
    (viewField : data 0=Encoding.vista.encode vista)
    (countsField : data 1=(Encoding.list Encoding.natural).encode values)
    (leaderField : data 2=Encoding.natural.encode ell)
    (orderField : data 3=Encoding.natural.encode order) :
    encodedInput data=Encoding.verifierInput.encode (vista,values,ell,order) := by
  simp only [encodedInput,viewField,countsField,leaderField,orderField,
    Encoding.verifierInput,Encoding.product,List.append_assoc]
theorem check_typed (data : Fin 30→List Bool) (vista : Executable.Vista)
    (values : List Nat) (ell order : Nat)
    (viewField : data 0=Encoding.vista.encode vista)
    (countsField : data 1=(Encoding.list Encoding.natural).encode values)
    (leaderField : data 2=Encoding.natural.encode ell)
    (orderField : data 3=Encoding.natural.encode order)
    (accepted : Bool) (tail : List Bool) (status : data 4=accepted::tail) :
    ∃ time ≤ Complexity.polynomial coefficient 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length,
      Executes check (file data) time
        (file (Function.update data 4 ((accepted && RealizabilityVerifier.verify vista values.toArray ell order)::tail))) := by
  have execution := check_executes data accepted tail status
  rw [encodedInput_fields data vista values ell order viewField countsField leaderField orderField,
    RealizabilityCheck.encodedVerifier_encode] at execution
  exact execution
end Counting.StackMachine.RealizabilityCall
end
section
namespace Counting.StackMachine.VistaComplement
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
def checks : Routine 128 := sequence ordersDifferent
  (sequence RealizabilityCall.check (sequence secondFields RealizabilityCall.check))
def fieldsLength (data : Fin 30→List Bool) : Nat :=
  (data 0).length+(data 1).length+(data 2).length+(data 3).length+(data 6).length+(data 7).length
def checksCoefficient : Nat := 2*RealizabilityCall.coefficient+100
theorem checks_executes (data : Fin 30→List Bool) (vista : Executable.Vista)
    (ell first second : Nat) (a b : List Nat)
    (viewField : data 0=Encoding.vista.encode vista)
    (firstCounts : data 1=(Encoding.list Encoding.natural).encode a)
    (leaderField : data 2=Encoding.natural.encode ell)
    (firstOrder : data 3=Encoding.natural.encode first)
    (secondOrder : data 6=Encoding.natural.encode second)
    (secondCounts : data 7=(Encoding.list Encoding.natural).encode b)
    (accepted : Bool) (tail : List Bool) (status : data 4=accepted::tail) :
    ∃time≤ Complexity.polynomial checksCoefficient 25 (fieldsLength data),
      Executes checks (file data) time
        (file (Function.update (secondFieldsData data) 4
          ((accepted && Encoding.verifyTwoOrders vista ell ((first,a),(second,b)))::tail))) := by
  let diff := first != second
  let passA := RealizabilityVerifier.verify vista a.toArray ell first
  let passB := RealizabilityVerifier.verify vista b.toArray ell second
  obtain ⟨t0,b0,r0⟩ := ordersDifferent_executes data accepted tail status
  rw [firstOrder,secondOrder,canonical_orders_different] at r0
  rw [firstOrder,secondOrder] at b0
  let d1 := Function.update data 4 ((accepted && diff)::tail)
  obtain ⟨t1,b1,r1⟩ := check_typed d1 vista a ell first
    (by simpa [d1] using viewField) (by simpa [d1] using firstCounts)
    (by simpa [d1] using leaderField) (by simpa [d1] using firstOrder)
    (accepted && diff) tail (by simp [d1])
  let d2 := Function.update d1 4 (((accepted && diff) && passA)::tail)
  have r2 := secondFields_executes d2
  let d3 := secondFieldsData d2
  obtain ⟨t3,b3,r3⟩ := check_typed d3 vista b ell second
    (by simpa [d3,secondFieldsData,d2,d1] using viewField)
    (by simpa [d3,secondFieldsData,d2,d1] using secondCounts)
    (by simpa [d3,secondFieldsData,d2,d1] using leaderField)
    (by simpa [d3,secondFieldsData,d2,d1] using secondOrder)
    ((accepted && diff) && passA) tail (by simp [d3,secondFieldsData,d2])
  have final : Function.update d3 4 ((((accepted && diff) && passA) && passB)::tail)=
      Function.update (secondFieldsData data) 4
        ((accepted && Encoding.verifyTwoOrders vista ell ((first,a),(second,b)))::tail) := by
    funext i
    by_cases i=4 <;> by_cases i=1 <;> by_cases i=3 <;>
      simp_all [d3,d2,d1,secondFieldsData,Encoding.verifyTwoOrders,diff,passA,passB,Bool.and_assoc]
  rw [final] at r3
  let L := fieldsLength data
  have lenA : (Encoding.verifierInput.encode (vista,a,ell,first)).length≤ L := by
    rw [←encodedInput_fields data vista a ell first viewField firstCounts leaderField firstOrder]
    simp only [encodedInput,List.length_append,L,fieldsLength];omega
  have lenB : (Encoding.verifierInput.encode (vista,b,ell,second)).length≤ L := by
    change (Encoding.vista.encode vista++((Encoding.list Encoding.natural).encode b++
      (Encoding.natural.encode ell++Encoding.natural.encode second))).length≤ _
    rw [←viewField,←secondCounts,←leaderField,←secondOrder]
    simp only [List.length_append,L,fieldsLength];omega
  have bound1 : t1≤ RealizabilityCall.coefficient*(L+1)^25 :=
    b1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 25))
  have bound3 : t3≤ RealizabilityCall.coefficient*(L+1)^25 :=
    b3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 25))
  have small : (Encoding.natural.encode first).length+(Encoding.natural.encode second).length≤ L := by
    rw [←firstOrder,←secondOrder];dsimp only [L,fieldsLength];omega
  have linear : L+1≤(L+1)^25 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,r0.sequence (r1.sequence (r2.sequence r3))⟩
  simp only [d2,d1,Function.update_of_ne (show (1:Fin 30)≠4 by decide),
    Function.update_of_ne (show (3:Fin 30)≠4 by decide),
    Function.update_of_ne (show (7:Fin 30)≠4 by decide),
    Function.update_of_ne (show (6:Fin 30)≠4 by decide)]
  change _≤(2*RealizabilityCall.coefficient+100)*(L+1)^25
  simp only [Nat.add_mul,Nat.mul_assoc]
  have lengths : (data 1).length+(data 3).length+(data 7).length+(data 6).length≤ L := by
    dsimp only [L,fieldsLength];omega
  omega
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.NetworkCertificate
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 200000
set_option maxHeartbeats 3000000
def erased (selected : List (Fin 30)) (data : Fin 30→List Bool) : Fin 30→List Bool :=
  fun r => if r∈selected then [] else data r
def clearFields (selected : List (Fin 30)) : Routine 128 :=
  clearRegisters (selected.map context)
theorem clearFields_executes (selected : List (Fin 30)) (data : Fin 30→List Bool)
    (bound : Nat) (bounded : ∀ r, (data r).length≤ bound) :
    ∃ time ≤ selected.length*(bound+2),
      Executes (clearFields selected) (file data) time (file (erased selected data)) := by
  obtain ⟨time,cost,run⟩ := clearRegisters_executes (selected.map context) (file data) bound (by
    intro r
    unfold file
    split
    · exact bounded _
    · simp)
  have result : clearedStore (selected.map context) (file data)=file (erased selected data) := by
    funext r
    by_cases inside : 100≤ r.val
    · let i : Fin 30 := ⟨r.val-100,by omega⟩
      have same : r=context i := by apply Fin.ext;dsimp [context,i];omega
      rw [same]
      simp [clearedStore,erased,List.mem_map,context.injective.eq_iff]
    · have absent : r∉selected.map context := by
        rintro member
        obtain ⟨i,_,equal⟩ := List.mem_map.mp member
        have value := congrArg (fun r : Fin 130 => r.val) equal
        change 100+i.val=r.val at value
        omega
      simp [clearedStore,absent,file,inside]
  rw [result] at run
  exact ⟨time,by simpa only [List.length_map] using cost,run⟩
def itemFields : List (Fin 30) := [0,1,3,6,7]
def item : Routine 128 := sequence (consumeField DagParser.vista 10 0)
  (sequence (consumeField VistaComplement.witnessParser 11 9)
    (sequence (moveExternal 9 5)
      (sequence VistaComplement.witnessFields
        (sequence VistaComplement.checks (clearFields itemFields)))))
def itemResult (data : Fin 30→List Bool) (viewSuffix witnessSuffix : List Bool)
    (accepted : Bool) (tail : List Bool) (vista : Executable.Vista)
    (ell : Nat) (certificate : Encoding.TwoOrderData) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update data 10 viewSuffix) 11 witnessSuffix)
    4 ((accepted && Encoding.verifyTwoOrders vista ell certificate)::tail)
def itemCoefficient := VistaComplement.checksCoefficient+50000
theorem item_executes (data : Fin 30→List Bool) (vista : Executable.Vista)
    (ell : Nat) (certificate : Encoding.TwoOrderData) (viewSuffix witnessSuffix : List Bool)
    (accepted : Bool) (tail : List Bool) (status : data 4=accepted::tail)
    (leader : data 2=Encoding.natural.encode ell)
    (views : data 10=Encoding.vista.encode vista++viewSuffix)
    (certs : data 11=Encoding.twoOrderWitness.encode certificate++witnessSuffix)
    (empty : ∀r:Fin 30,r∈([0,1,3,5,6,7,9]:List (Fin 30)) → data r=[])
    (bound : Nat) (bounded : ∀r,(data r).length≤ bound)
    (payload : (Encoding.vista.encode vista).length+
      (Encoding.natural.encode ell).length+(Encoding.twoOrderWitness.encode certificate).length≤ bound) :
    ∃ time ≤ Complexity.polynomial itemCoefficient 25 bound,
      Executes item (file data) time
        (file (itemResult data viewSuffix witnessSuffix accepted tail vista ell certificate)) := by
  rcases certificate with ⟨⟨first,a⟩,⟨second,b⟩⟩
  obtain ⟨t0,b0,r0⟩ := consumeField_executes DagParser.vista data 10 0 (by decide) (by decide)
    (by decide) (by decide) (by decide) vista viewSuffix accepted tail views status
    (empty 5 (by simp)) (empty 0 (by simp))
  let d1 := Function.update (Function.update data 10 viewSuffix) 0 (Encoding.vista.encode vista)
  obtain ⟨t1,b1,r1⟩ := consumeField_executes VistaComplement.witnessParser d1 11 9
    (by decide) (by decide) (by decide) (by decide) (by decide)
    ((first,a),(second,b)) witnessSuffix accepted tail
    (by simpa [d1] using certs) (by simp [d1,status])
    (by simp [d1,empty 5 (by simp)]) (by simp [d1,empty 9 (by simp)])
  let d2 := Function.update (Function.update d1 11 witnessSuffix) 9
    (Encoding.twoOrderWitness.encode ((first,a),(second,b)))
  have r2 := moveExternal_executes d2 9 5 (by decide) (by simp [d2,d1,empty 5 (by simp)])
  let d3 := Function.update (Function.update d2 5 (d2 9)) 9 []
  obtain ⟨t3,b3,r3⟩ := VistaComplement.witnessFields_executes d3 first second a b accepted tail
    (by simp [d3,d2,d1,status]) (by simp [d3,d2])
    (by simp [d3,d2,d1,empty 3 (by simp)]) (by simp [d3,d2,d1,empty 1 (by simp)])
    (by simp [d3,d2,d1,empty 6 (by simp)]) (by simp [d3,d2,d1,empty 7 (by simp)])
  let d4 := VistaComplement.witnessFieldsData d3 first second a b
  have fields : ∀r, d4 r=(if r=0 then Encoding.vista.encode vista else
      if r=1 then (Encoding.list Encoding.natural).encode a else if r=2 then Encoding.natural.encode ell else
      if r=3 then Encoding.natural.encode first else if r=5 then [] else
      if r=6 then Encoding.natural.encode second else if r=7 then (Encoding.list Encoding.natural).encode b else
      if r=9 then [] else if r=10 then viewSuffix else if r=11 then witnessSuffix else data r) := by
    intro r
    fin_cases r <;> simp [d4,VistaComplement.witnessFieldsData,VistaComplement.orderFieldsData,d3,d2,d1,leader]
  obtain ⟨t4,b4,r4⟩ := VistaComplement.checks_executes d4 vista ell first second a b
    (by simp [fields]) (by simp [fields]) (by simp [fields]) (by simp [fields])
    (by simp [fields]) (by simp [fields]) accepted tail (by simp [fields,status])
  let d5 := Function.update (VistaComplement.secondFieldsData d4) 4
    ((accepted && Encoding.verifyTwoOrders vista ell ((first,a),(second,b)))::tail)
  have lengths : (Encoding.twoOrderWitness.encode ((first,a),(second,b))).length=
      (Encoding.natural.encode first).length+((Encoding.list Encoding.natural).encode a).length+
      (Encoding.natural.encode second).length+((Encoding.list Encoding.natural).encode b).length := by
    simp only [Encoding.twoOrderWitness,Encoding.orderWitness,Encoding.product,List.length_append]
    omega
  have suffixV : viewSuffix.length≤ bound := by have := bounded 10;rw [views,List.length_append] at this;omega
  have suffixC : witnessSuffix.length≤ bound := by have := bounded 11;rw [certs,List.length_append] at this;omega
  have statusLength : (accepted::tail).length≤ bound := by simpa only [←status] using bounded 4
  have normalPayload := payload
  have normalLengths := lengths
  have normalStatus := statusLength
  simp only [Encoding.vista,Encoding.transport,Encoding.product,Encoding.twoOrderWitness,
    Encoding.orderWitness,List.length_append,Encoding.natural_length,List.length_cons]
    at normalPayload normalLengths normalStatus
  have bounded5 : ∀r,(d5 r).length≤ bound := by
    intro r
    fin_cases r <;> simp [d5,VistaComplement.secondFieldsData,fields]
    all_goals first | exact bounded _ | omega
  obtain ⟨t5,b5,r5⟩ := clearFields_executes itemFields d5 bound bounded5
  have final : erased itemFields d5=itemResult data viewSuffix witnessSuffix accepted tail
      vista ell ((first,a),(second,b)) := by
    funext r
    simp only [erased,itemFields,List.mem_cons,List.not_mem_nil,or_false]
    by_cases inList : r=0 ∨ r=1 ∨ r=3 ∨ r=6 ∨ r=7
    · rw [if_pos inList]
      rcases inList with rfl|rfl|rfl|rfl|rfl
      · simp [itemResult,empty 0 (by simp)]
      · simp [itemResult,empty 1 (by simp)]
      · simp [itemResult,empty 3 (by simp)]
      · simp [itemResult,empty 6 (by simp)]
      · simp [itemResult,empty 7 (by simp)]
    · rw [if_neg inList]
      simp only [not_or] at inList
      obtain ⟨n0,n1,n3,n6,n7⟩ := inList
      by_cases r4 : r=4
      · subst r4;simp [d5,itemResult]
      simp only [d5,VistaComplement.secondFieldsData,itemResult,Function.update_of_ne r4,Function.update_of_ne n1,
        Function.update_of_ne n3,fields]
      by_cases r10 : r=10
      · subst r10;simp
      by_cases r11 : r=11
      · subst r11;simp
      rw [Function.update_of_ne r11,Function.update_of_ne r10]
      simp only [n0,n1,n3,n6,n7,r10,r11,if_false]
      by_cases r2 : r=2
      · subst r2;simp [leader]
      by_cases r5 : r=5
      · subst r5;simp [empty 5 (by simp)]
      by_cases r9 : r=9
      · subst r9;simp [empty 9 (by simp)]
      simp only [r2,r5,r9,if_false]
  rw [final] at r5
  have fieldsBound : VistaComplement.fieldsLength d4≤ bound := by
    simp [VistaComplement.fieldsLength,fields]
    omega
  have checksBound := b4.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right fieldsBound 1) 25))
  have witnessLength : (Encoding.twoOrderWitness.encode ((first,a),(second,b))).length≤ bound := by omega
  have witnessBound := b3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right witnessLength 1) 4))
  have p4 : (bound+1)^4≤(bound+1)^25 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : bound+1≤(bound+1)^25 := Nat.le_self_pow (by decide) _
  have coefficient0 : DagParser.vista.coefficient=3890 := rfl
  have exponent0 : DagParser.vista.exponent=4 := rfl
  have coefficient1 : VistaComplement.witnessParser.coefficient≤10000 := by decide
  have exponent1 : VistaComplement.witnessParser.exponent≤4 := by decide
  have c0 := bounded 10
  have c1 : (d1 11).length≤ bound := by simpa [d1] using bounded 11
  have firstBound : t0≤3890*(bound+1)^25+14*bound+12 := by
    have powers := (Nat.pow_le_pow_left (Nat.add_le_add_right c0 1) 4).trans p4
    have product := Nat.mul_le_mul_left 3890 powers
    simp only [Complexity.polynomial,coefficient0,exponent0] at b0
    omega
  have secondBound : t1≤10000*(bound+1)^25+14*bound+12 := by
    have powers := (Nat.pow_le_pow_left (Nat.add_le_add_right c1 1) VistaComplement.witnessParser.exponent).trans
      (Nat.pow_le_pow_right (by omega : 1≤ bound+1) (exponent1.trans (by decide : 4≤25)))
    have product := Nat.mul_le_mul coefficient1 powers
    unfold Complexity.polynomial at b1
    omega
  have thirdBound := witnessBound.trans (Nat.mul_le_mul_left 16300 p4)
  have moveSize : (d2 9).length≤ bound := by simpa [d2] using witnessLength
  refine ⟨_,?_,r0.sequence (r1.sequence (r2.sequence (r3.sequence (r4.sequence r5))))⟩
  change t4≤ VistaComplement.checksCoefficient*(bound+1)^25 at checksBound
  change t5≤5*(bound+2) at b5
  simp only [Complexity.polynomial,itemCoefficient,Nat.add_mul]
  omega
end Counting.StackMachine.NetworkCertificate
end


