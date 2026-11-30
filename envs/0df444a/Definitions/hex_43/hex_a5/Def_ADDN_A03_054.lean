-- Prove2me | Definitions.hex_43.hex_a5.Def_ADDN_A03_054
-- name    : ADDN_A03_054
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:47:11.098054+00:00
-- url     : https://prove2.me/theorems/43a5ac7a-58fe-5fbd-94a3-38de391ab14e
-- title:
--   ADDN library part A03_054
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityInputBottom`, `Counting.StackRealizabilityInputShape`, `Counting.NetworkVistaBundleValues`, `Counting.NetworkVistaBundleBounds`, `Counting.NetworkVistaBundleSpec`, `Counting.NetworkCertificateSpec`, `Counting.StackNetworkCertificateParser`, `Counting.DagRawLabels` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_045`, `Definitions.Def_ADDN_A02_049`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_39.hex_59.Def_ADDN_A02_045
import Definitions.hex_1b.hex_2e.Def_ADDN_A02_049

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def inputBottomRoles : Fin 9 ↪ Fin 100 := ⟨![81,87,85,0,1,2,3,4,5],by decide⟩
def inputBottom : Routine 98 := mapRegisters inputBottomRoles countOneGuard
theorem inputBottom_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (length : values.length=vista.nodes.size)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 60*(((Encoding.list Encoding.natural).encode values).length+vista.nodes.size+1),
      Executes inputBottom (inputCountStore vista values ell order (accepted::tail)) time
        (inputCountStore vista values ell order
          ((accepted && decide (RealizabilityVerifier.weight values.toArray vista.bottom=1))::tail)) := by
  let start := inputCountStore vista values ell order (accepted::tail)
  let localStore : Store 7 := start ∘ inputBottomRoles
  obtain ⟨time,bound,run⟩ := countOneGuard_bottom_executes localStore accepted tail
    (by simp [localStore,start,inputBottomRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by intro i large;fin_cases i <;> simp_all [localStore,start,inputBottomRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    vista valid values.toArray (by simpa only [List.size_toArray] using length)
    (by simp [localStore,start,inputBottomRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by simp [localStore,start,inputBottomRoles,inputCountStore,length])
  refine ⟨time,?_,?_⟩
  · simpa [localStore,start,inputBottomRoles,inputCountStore,inputNodesStore,inputFieldsStore,length] using bound
  · apply relocate_executes_frame countOneGuard inputBottomRoles start _ localStore _ time rfl _ _ run
    · intro i
      fin_cases i <;> simp [localStore,start,inputBottomRoles,inputCountStore,inputNodesStore,inputFieldsStore]
    · intro i outside
      have different:i≠85 := by intro same;subst i;exact outside 2 rfl
      by_cases a:i=87 <;> by_cases b:i=80 <;>
        simp_all [start,inputCountStore,inputNodesStore,inputFieldsStore]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def inputShapeRoles : Fin 22 ↪ Fin 100 :=
  ⟨![73,85,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,70,18,74,20,87],by decide⟩
def inputShape : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 81 70 0))
  (sequence (mapRegisters inputShapeRoles countsShape) (sequence (clear 73) (clear 74)))
theorem inputNaturalSum_size (values : List Nat) :
    values.sum.size ≤ (Encoding.sequence Encoding.natural values).length := by
  induction values with
  | nil => decide
  | cons value values ih =>
    have bounded := nat_add_size_le value values.sum
    simp only [List.sum_cons,Encoding.sequence,List.length_append,Encoding.natural_length]
    omega
theorem inputShape_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 5000*((((Encoding.list Encoding.node).encode vista.nodes.toList).length+
        ((Encoding.list Encoding.natural).encode values).length)+1)^3,
      Executes inputShape (inputCountStore vista values ell order (accepted::tail)) time
        (inputCountStore vista values ell order
          ((accepted && countsShapeCheck values.toArray vista.nodes.size)::tail)) := by
  let start := inputCountStore vista values ell order (accepted::tail)
  let word := (Encoding.list Encoding.natural).encode values
  have copying := copy_executes 97 (81:Fin 100) 70 0 (by decide) (by decide) (by decide)
    start (by simp [start,inputCountStore,inputNodesStore,inputFieldsStore])
  have sourceAt : start 81=word := by simp [start,inputCountStore,inputNodesStore,inputFieldsStore,word]
  have emptyAt : start 70=[] := by simp [start,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [sourceAt,emptyAt,List.append_nil] at copying
  let copied := Function.update start 70 word
  let localStore : Store 20 := copied ∘ inputShapeRoles
  obtain ⟨time,bound,checking⟩ := countsShape_executes localStore accepted tail
    (by simp [localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by intro i small different;fin_cases i <;> simp_all [localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by simp [localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by simp [localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    0 vista.nodes.size
    (by simp [localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,inputFieldsStore])
    (by simp [localStore,copied,start,inputShapeRoles,inputCountStore])
    values [] (by simp [localStore,copied,inputShapeRoles,word])
  let next := (accepted && countsShapeCheck values.toArray vista.nodes.size)::tail
  let scanned := Function.update (Function.update (inputCountStore vista values ell order next)
    73 (List.replicate values.length true)) 74 values.sum.bits
  have scanning : Executes (mapRegisters inputShapeRoles countsShape) copied time scanned := by
    apply relocate_executes_frame countsShape inputShapeRoles copied scanned localStore
      (countsShapeStore localStore accepted tail [] 0 vista.nodes.size values) time rfl _ _ checking
    · intro i
      fin_cases i <;> simp [scanned,localStore,copied,start,inputShapeRoles,inputCountStore,inputNodesStore,
        inputFieldsStore,countsShapeStore,next,countsShapeCheck,Bool.and_assoc]
    · intro i outside
      have n70:i≠70 := by intro same;subst i;exact outside 17 rfl
      have n73:i≠73 := by intro same;subst i;exact outside 0 rfl
      have n74:i≠74 := by intro same;subst i;exact outside 19 rfl
      have n85:i≠85 := by intro same;subst i;exact outside 1 rfl
      by_cases a:i=87 <;> by_cases b:i=80 <;>
        simp_all [scanned,copied,start,inputCountStore,inputNodesStore,inputFieldsStore]
  have clearCount := clear_executes (73:Fin 100) scanned
  have countAt : scanned 73=List.replicate values.length true := by simp [scanned]
  rw [countAt,List.length_replicate] at clearCount
  let cleared := Function.update scanned 73 []
  have clearSum := clear_executes (74:Fin 100) cleared
  have sumAt : cleared 74=values.sum.bits := by simp [cleared,scanned]
  rw [sumAt,Encoding.bits_length] at clearSum
  have final : Function.update cleared 74 []=inputCountStore vista values ell order next := by
    funext i
    by_cases a:i=73 <;> by_cases b:i=74 <;>
      simp_all [cleared,scanned,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [final] at clearSum
  change time ≤ 2030*(word.length+0+vista.nodes.size+1)^3 at bound
  simp only [Nat.add_zero] at bound
  have nodeCount : vista.nodes.size ≤ ((Encoding.list Encoding.node).encode vista.nodes.toList).length := by
    have small := EncodingPrograms.VerifiedParser.sequence_count_le (codec:=Encoding.node)
      (by intro node;rw [Encoding.node_length];unfold Encoding.nodeBits;omega) vista.nodes.toList
    change vista.nodes.size ≤ (Encoding.natural.encode vista.nodes.toList.length++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [Array.length_toList,List.length_append] at small ⊢
    omega
  have valueCount : values.length ≤ word.length := by
    have small := EncodingPrograms.VerifiedParser.sequence_count_le (codec:=Encoding.natural)
      (by intro value;rw [Encoding.natural_length];omega) values
    change values.length ≤ (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length
    rw [List.length_append];omega
  have sumSmall : values.sum.size ≤ word.length := by
    have small := inputNaturalSum_size values
    change values.sum.size ≤ (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length
    rw [List.length_append];omega
  let S := ((Encoding.list Encoding.node).encode vista.nodes.toList).length+word.length+1
  have limit : time ≤ 2030*S^3 := bound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3))
  have linear : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have wordSmall : word.length ≤ S := by dsimp only [S];omega
  exact ⟨_,by change 5*word.length+2+1+(time+1+(values.length+1+1+(values.sum.size+1))) ≤ 5000*S^3;omega,
    copying.sequence (scanning.sequence (clearCount.sequence clearSum))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
def receivedPairs (receiver:Nat) : List (Executable.Vista×Array Nat) → List (Executable.Vista×Nat)
  | []=>[]
  | (vista,row)::rest=>
    let count:=row[receiver]?.getD 0
    if count=0 then receivedPairs receiver rest else (vista,count)::receivedPairs receiver rest
theorem receivedPairs_length_le (receiver:Nat) (pairs:List (Executable.Vista×Array Nat)) :
    (receivedPairs receiver pairs).length≤ pairs.length:=by
  induction pairs with
  | nil=>rfl
  | cons pair pairs ih=>
    obtain ⟨vista,row⟩:=pair
    simp only [receivedPairs,List.length_cons]
    split
    · exact ih.trans (Nat.le_succ _)
    · simpa only [List.length_cons] using Nat.succ_le_succ ih
theorem receivedPairs_positive (receiver:Nat) (pairs:List (Executable.Vista×Array Nat)) :
    ∀message∈receivedPairs receiver pairs,0 < message.2:=by
  induction pairs with
  | nil=>simp [receivedPairs]
  | cons pair pairs ih=>
    obtain ⟨vista,row⟩:=pair
    simp only [receivedPairs]
    split
    · exact ih
    · intro message present
      simp only [List.mem_cons] at present
      rcases present with rfl|present
      · dsimp;omega
      · exact ih message present
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
theorem receivedPairs_code_length_le (receiver:Nat) (pairs:List (Executable.Vista×Array Nat)) :
    (Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) (receivedPairs receiver pairs)).length≤
      (Encoding.sequence Encoding.vista (pairs.map Prod.fst)).length+
      (Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)).length := by
  induction pairs with
  | nil=>rfl
  | cons pair pairs ih=>
    obtain ⟨vista,row⟩:=pair
    by_cases zero:row[receiver]?.getD 0=0
    · simp only [receivedPairs,if_pos zero,List.map_cons,Encoding.sequence,List.length_append]
      omega
    · have member:row[receiver]?.getD 0∈row.toList:=by
        cases lookup:row[receiver]? with
        | none=>simp [lookup] at zero
        | some amount=>
          simpa only [lookup,Option.getD_some,Array.mem_toList_iff] using Array.mem_of_getElem? lookup
      have codeBound:=Encoding.array_member_length_le Encoding.natural row (row[receiver]?.getD 0) member
      have productLength:((Encoding.product Encoding.vista Encoding.natural).encode (vista,row[receiver]?.getD 0)).length=
          (Encoding.vista.encode vista).length+(Encoding.natural.encode (row[receiver]?.getD 0)).length:=by
        simp only [Encoding.product,List.length_append]
      simp only [receivedPairs,if_neg zero,List.map_cons,Encoding.sequence,List.length_append,productLength]
      omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
theorem receivedPairs_senderBundles (n : Nat) (graph : Simulation.RoundGraph)
    (views : Fin n → Executable.Vista) (receiver : Fin n) (senders : List (Fin n)) :
    receivedPairs receiver.val (senders.map (fun sender=>(views sender,graph[sender.val]?.getD #[])))=
      Executable.senderBundles senders (Encoding.matrixEdge graph n) views receiver := by
  induction senders with
  | nil=>rfl
  | cons sender senders ih=>
    simp only [List.map_cons,receivedPairs,Executable.senderBundles,List.filterMap_cons,
      Encoding.matrixEdge]
    split <;> simp_all [Executable.senderBundles,Encoding.matrixEdge]
theorem receivedPairs_allAgents (n : Nat) (graph : Simulation.RoundGraph)
    (views : Fin n → Executable.Vista) (receiver : Fin n) :
    receivedPairs receiver.val ((List.finRange n).map (fun sender=>(views sender,graph[sender.val]?.getD #[])))=
      Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver :=
  receivedPairs_senderBundles n graph views receiver _
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.NetworkCertificate
open Encoding
abbrev Input := Nat × List Executable.Vista × List TwoOrderData
def codec : Encoding.Codec Input :=
  Encoding.product Encoding.natural
    (Encoding.product (Encoding.list Encoding.vista) Encoding.networkWitness)
def checkPairs (ell : Nat) (pairs : List (Executable.Vista × TwoOrderData)) : Bool :=
  pairs.all (fun pair => Encoding.verifyTwoOrders pair.1 ell pair.2)
def check (ell : Nat) (views : List Executable.Vista) (certificates : List TwoOrderData) : Bool :=
  (views.length == certificates.length) && checkPairs ell (views.zip certificates)
def predicate (bits : List Bool) : Bool :=
  match codec.decodeExact bits with
  | none => false
  | some input => check input.1 input.2.1 input.2.2
theorem predicate_encoded (input : Input) : predicate (codec.encode input)=check input.1 input.2.1 input.2.2 := by
  rw [predicate,(codec.decodeExact_iff _ _).mpr rfl]
theorem predicate_malformed (bits : List Bool) (invalid : codec.decodeExact bits=none) :
    predicate bits=false := by simp [predicate,invalid]
theorem check_length_mismatch (ell : Nat) (views : List Executable.Vista)
    (certificates : List TwoOrderData) (different : views.length≠certificates.length) :
    check ell views certificates=false := by simp [check,different]
theorem check_empty (ell : Nat) : check ell [] []=true := rfl
theorem check_iff (ell : Nat) (views : List Executable.Vista) (certificates : List TwoOrderData) :
    check ell views certificates=true ↔
      views.length=certificates.length ∧ ∀ i : Fin views.length,
        ∃ certificate, certificates[i.val]?=some certificate ∧
          Encoding.verifyTwoOrders views[i.val] ell certificate=true := by
  simp only [check,Bool.and_eq_true,beq_iff_eq]
  apply and_congr_right
  intro same
  simp only [checkPairs,List.all_eq_true,List.forall_mem_iff_forall_getElem,
    List.length_zip,List.getElem_zip]
  constructor
  · intro checked i
    let certificate := certificates[i.val]'(by omega)
    refine ⟨certificate,by simp [certificate],?_⟩
    exact checked i.val (by omega)
  · intro checked i inside
    obtain ⟨certificate,lookup,accepted⟩ := checked ⟨i,by omega⟩
    have cert : certificates[i]'(by omega)=certificate := by
      exact (List.getElem?_eq_some_iff.mp lookup).2
    simpa only [cert] using accepted
theorem check_inputVistas (input : Simulation.Input) (certificates : List TwoOrderData) :
    check (Encoding.inputLeaderCount input) (Encoding.inputVistas input).toList certificates=
      Encoding.verifyNetworkWitness input certificates := by
  apply Bool.eq_iff_iff.mpr
  rw [check_iff,Encoding.verifyNetworkWitness_iff]
  constructor
  · rintro ⟨length,checked⟩
    refine ⟨by simpa using length.symm,?_⟩
    intro agent
    obtain ⟨certificate,lookup,accepted⟩ := checked ⟨agent.val,by simp⟩
    exact ⟨certificate,lookup,by simpa only [Encoding.agentVista,Array.getElem_toList] using accepted⟩
  · rintro ⟨length,checked⟩
    refine ⟨by simpa using length.symm,?_⟩
    intro agent
    obtain ⟨certificate,lookup,accepted⟩ := checked ⟨agent.val,by simpa using agent.isLt⟩
    exact ⟨certificate,lookup,by simpa only [Encoding.agentVista,Array.getElem_toList] using accepted⟩
end Counting.NetworkCertificate
end
section
namespace Counting.StackMachine.NetworkCertificate
open EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem vista_encoding_positive (vista : Executable.Vista) :
    0 < (Encoding.vista.encode vista).length := by
  change 0 < ((Encoding.list Encoding.node).encode vista.nodes.toList ++
    Encoding.natural.encode vista.bottom).length
  simp only [List.length_append,Encoding.natural_length]
  omega
theorem witness_encoding_positive (certificate : Encoding.TwoOrderData) :
    0 < (Encoding.twoOrderWitness.encode certificate).length := by
  simp only [Encoding.twoOrderWitness,Encoding.orderWitness,Encoding.product,
    List.length_append,Encoding.natural_length]
  omega
def viewsParser : VerifiedParser 15 0 1 2 (List Executable.Vista) (Encoding.list Encoding.vista) :=
  listParser 0 NetworkRecognition.roundRoles DagParser.vista (by decide) vista_encoding_positive
def certificatesParser : VerifiedParser 15 0 1 2 (List Encoding.TwoOrderData) Encoding.networkWitness :=
  listParser 0 DagParser.outerRoles VistaComplement.witnessParser (by decide) witness_encoding_positive
def parser : VerifiedParser 15 0 1 2 Counting.NetworkCertificate.Input Counting.NetworkCertificate.codec :=
  DagParser.natural.product (by decide) (by decide) (by decide)
    (viewsParser.product (by decide) (by decide) (by decide) certificatesParser)
theorem parser_computes : ComputesIn parser.recognition.program
    (fun input => [(Counting.NetworkCertificate.codec.decodeExact input).isSome])
    (Complexity.polynomial (parser.coefficient+20) (max 1 parser.exponent)) :=
  parser.recognition_computes
theorem parser_exponent : max 1 parser.exponent ≤ 27 := by decide
theorem viewsParser_coefficient : viewsParser.coefficient ≤ 20000 := by decide
theorem viewsParser_exponent : viewsParser.exponent ≤ 5 := by decide
theorem certificatesParser_coefficient : certificatesParser.coefficient ≤ 20000 := by decide
theorem certificatesParser_exponent : certificatesParser.exponent ≤ 5 := by decide
end Counting.StackMachine.NetworkCertificate
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem rawUpdate_bottom_leader (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    ((rawUpdate old messages degree).node (rawUpdate old messages degree).bottom).leader =
      (old.node old.bottom).leader := by
  unfold rawUpdate
  rw [node_push_last]
end Counting.Executable
namespace Counting.Encoding
open Executable
theorem rawInputVistaRun_leader (input : Simulation.Input) (depth : Nat) (receiver : InputAgent input) :
    ((rawInputVistaRun input depth receiver).node (rawInputVistaRun input depth receiver).bottom).leader =
      inputLeader input receiver := by
  induction depth with
  | zero => simp [rawInputVistaRun,initialVista,Vista.node]
  | succ depth ih => simpa only [rawInputVistaRun,rawUpdate_bottom_leader] using ih
end Counting.Encoding
end


