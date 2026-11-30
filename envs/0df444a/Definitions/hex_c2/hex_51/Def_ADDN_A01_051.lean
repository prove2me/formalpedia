-- Prove2me | Definitions.hex_c2.hex_51.Def_ADDN_A01_051
-- name    : ADDN_A01_051
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:22:21.821524+00:00
-- url     : https://prove2.me/theorems/c251dbba-da2d-5067-bf88-281b3dc1f85d
-- title:
--   ADDN library part A01_051
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityIncoming`, `Counting.StackRealizabilityNodeIncidence`, `Counting.StackRealizabilityIncidenceRead`, `Counting.StackRealizabilitySelectedIncidence`, `Counting.StackRealizabilityIncidenceItem`, `Counting.StackRealizabilityIncidenceLoop`, `Counting.StackRealizabilityIncidenceRow`, `Counting.StackRealizabilityIncidenceValues`, `Counting.StackRealizabilityIncidenceRows`, `Counting.StackRealizabilityIncidenceOutside`, `Counting.StackRealizabilityIncidenceMatrix`, `Counting.StackRealizabilityGraphExpr`, `Counting.ComplexityComplements`, `Counting.ComplexityComposition`, `Counting.MachineBooleanDecision`, `Counting.RealizabilityKnowledge`, `Counting.EncodingRecognition`, `Counting.StackRealizabilityVistaParser`, `Counting.NetworkVistaInitialLoop`, `Counting.NetworkRecognitionLeaders`, `Counting.NetworkVistaRead`, `Counting.NetworkVistaParse` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {registers : Nat}
def positiveBitsFlag (source flag : Fin (registers+2)) : Routine registers:=
  sequence (DagValidation.emptyFlag source flag) (negateFlag registers flag)
theorem positiveBitsFlag_executes (source flag : Fin (registers+2)) (store : Store registers)
    (value : Nat) (contents : store source=value.bits) :
    ∃ time ≤ 6, Executes (positiveBitsFlag source flag) store time
      (Function.update store flag (decide (0<value)::store flag)):=by
  have testing:=DagValidation.emptyFlag_executes source flag store
  rw [contents] at testing
  let tested:=Function.update store flag (decide (value.bits=[])::store flag)
  have negating:=negateFlag_executes registers flag tested (decide (value.bits=[])) (store flag) (by simp [tested])
  have positive : (!decide (value.bits=[]))=decide (0<value):=by
    have zero : value.bits=[] ↔ value=0:=by
      constructor
      · intro same
        have equal:=congrArg Encoding.value same
        simpa only [Encoding.value_bits,Encoding.value] using equal
      · intro same;rw [same];rfl
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,zero]
    omega
  rw [positive] at negating
  have same : Function.update tested flag (decide (0<value)::store flag)=
      Function.update store flag (decide (0<value)::store flag):=by simp [tested]
  rw [same] at negating
  have bound : DagValidation.emptyFlagCost value.bits ≤ 3:=by
    unfold DagValidation.emptyFlagCost
    split_ifs <;> omega
  exact ⟨_,by omega,testing.sequence negating⟩
def incomingPositive : Routine 19:=sequence AnchorFind.lookup
  (sequence (positiveBitsFlag 18 19) (clear 18))
theorem incomingPositive_executes (node : Executable.Node) (query : Nat) (suffix : List Bool) :
    ∃ time ≤ 6000*((Encoding.node.encode node).length+suffix.length+query.size+1)^3,
      Executes incomingPositive
        (AnchorFind.bank ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix)
          query.bits [] [] [] []) time
        (AnchorFind.bank suffix query.bits [] [decide (0<Executable.countFrom node query)] [] []):=by
  obtain ⟨lookupTime,lookupBound,lookupRun⟩:=AnchorFind.lookup_countFrom node query suffix
  let count:=Executable.countFrom node query
  let looked:=AnchorFind.bank suffix query.bits count.bits [] [] []
  obtain ⟨positiveTime,positiveBound,positiveRun⟩:=positiveBitsFlag_executes (18:Fin 21) 19 looked count (by simp [looked,AnchorFind.bank])
  have flagEmpty : looked 19=[]:=by simp [looked,AnchorFind.bank]
  rw [flagEmpty] at positiveRun
  let tested:=Function.update looked 19 [decide (0<count)]
  have clearing:=clear_executes (18:Fin 21) tested
  have countAt : tested 18=count.bits:=by simp [tested,looked,AnchorFind.bank]
  rw [countAt,Encoding.bits_length] at clearing
  have final : Function.update tested 18 []=AnchorFind.bank suffix query.bits [] [decide (0<count)] [] []:=by
    funext r
    fin_cases r <;> simp [tested,looked,AnchorFind.bank]
  rw [final] at clearing
  have suffixBound:=DagValidation.nodeSuffix_length_le node
  have incomingBound : ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).length ≤
      (Encoding.node.encode node).length:=by
    unfold DagValidation.nodeSuffix at suffixBound
    simp only [List.length_append] at suffixBound
    omega
  have countSize : count.size ≤ (Encoding.node.encode node).length:=by
    simpa only [Encoding.node_length] using Encoding.redBits_le_node node query
  let S:=(Encoding.node.encode node).length+suffix.length+query.size+1
  have lookupLimit : lookupTime ≤ 5000*S^3:=by
    apply lookupBound.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    change ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix).length+query.size+1 ≤ S
    simp only [List.length_append]
    dsimp only [S]
    omega
  have linear : S ≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 6000*S^3;dsimp only [S] at lookupLimit linear one ⊢;omega,
    lookupRun.sequence (positiveRun.sequence clearing)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def incidenceMetadata : List (Fin 34):=[23,24,25,26,27,28]
def nodeIncidence : Routine 32:=sequence AnchorCoefficient.readNode
  (sequence AnchorCoefficient.findCount
    (sequence AnchorCoefficient.prepareQuery
      (sequence (Compare.preservingEquality 28 AnchorCoefficient.equalityRoles)
        (sequence (positiveBitsFlag 27 22) (clearRegisters incidenceMetadata)))))
theorem nodeIncidence_executes (node : Executable.Node) (query : Nat) (suffix result : List Bool) :
    ∃ time ≤ 8000*((Encoding.node.encode node).length+suffix.length+query.size+1)^3,
      Executes nodeIncidence
        (AnchorCoefficient.file (Encoding.node.encode node++suffix) query.bits result [] [] [] [] [] [] []) time
        (AnchorCoefficient.file suffix query.bits (decide (0<Executable.countFrom node query)::result)
          [] [] [] [] [] [] [decide (node.parent=some query)]):=by
  obtain ⟨readTime,readBound,reading⟩:=AnchorCoefficient.readNode_executes node query suffix result
  obtain ⟨findTime,findBound,finding⟩:=AnchorCoefficient.findCount_executes node query suffix result
  let found:=AnchorCoefficient.file suffix query.bits result node.level.bits
    (DagValidation.parentCode node).bits [node.leader] node.degree.bits
    (Executable.countFrom node query).bits [] []
  obtain ⟨prepareTime,prepareBound,preparing⟩:=AnchorCoefficient.prepareQuery_executes found query
    (by simp [found,AnchorCoefficient.file]) (by simp [found,AnchorCoefficient.file])
    (by simp [found,AnchorCoefficient.file]) (by simp [found,AnchorCoefficient.file])
  let prepared:=Function.update found 28 (query+1).bits
  have comparing:=Compare.preservingEquality_executes 28 AnchorCoefficient.equalityRoles prepared
    (by simp [prepared,found,AnchorCoefficient.file,AnchorCoefficient.equalityRoles])
    (by simp [prepared,found,AnchorCoefficient.file,AnchorCoefficient.equalityRoles])
    (by simp [prepared,found,AnchorCoefficient.file,AnchorCoefficient.equalityRoles])
  change Executes (Compare.preservingEquality 28 AnchorCoefficient.equalityRoles) prepared
    (Compare.preservingCost (prepared 24) (prepared 28))
    (Function.update prepared 32 (decide (prepared 24=prepared 28)::prepared 32)) at comparing
  have parentAt : prepared 24=(DagValidation.parentCode node).bits:=by simp [prepared,found,AnchorCoefficient.file]
  have successorAt : prepared 28=(query+1).bits:=by simp [prepared]
  have flagAt : prepared 32=[]:=by simp [prepared,found,AnchorCoefficient.file]
  rw [parentAt,successorAt,flagAt] at comparing
  simp only [Encoding.bits_injective.eq_iff,AnchorCoefficient.parentCode_eq] at comparing
  let compared:=Function.update prepared 32 [decide (node.parent=some query)]
  obtain ⟨positiveTime,positiveBound,positiveRun⟩:=positiveBitsFlag_executes (27:Fin 34) 22 compared
    (Executable.countFrom node query) (by simp [compared,prepared,found,AnchorCoefficient.file])
  have resultAt : compared 22=result:=by simp [compared,prepared,found,AnchorCoefficient.file]
  rw [resultAt] at positiveRun
  let tested:=Function.update compared 22 (decide (0<Executable.countFrom node query)::result)
  have parentBound:=DagValidation.node_metadata_size_le node
  have degreeBound : node.degree.size≤(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have countBound : (Executable.countFrom node query).size≤(Encoding.node.encode node).length:=by
    simpa only [Encoding.node_length] using Encoding.redBits_le_node node query
  have successorBound : (query+1).size≤ query.size+1:=by
    have bound:=DagValidation.increment_length_le query.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using bound
  have cleanupLimit (r : Fin 34) (member : r∈incidenceMetadata) :
      (tested r).length≤(Encoding.node.encode node).length+query.size+1:=by
    simp only [incidenceMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [tested,compared,prepared,found,AnchorCoefficient.file,Encoding.bits_length]
    all_goals omega
  obtain ⟨cleanupTime,cleanupBound,cleanup⟩:=DagValidation.clear_selected_executes incidenceMetadata tested
    ((Encoding.node.encode node).length+query.size+1) cleanupLimit
  have final : clearedStore incidenceMetadata tested=
      AnchorCoefficient.file suffix query.bits (decide (0<Executable.countFrom node query)::result)
        [] [] [] [] [] [] [decide (node.parent=some query)]:=by
    funext r
    fin_cases r <;> simp [clearedStore,incidenceMetadata,tested,compared,prepared,found,AnchorCoefficient.file]
  rw [final] at cleanup
  have equalityBound:=Compare.preservingCost_le (DagValidation.parentCode node).bits (query+1).bits
  simp only [Encoding.bits_length] at equalityBound
  have incomingBound : ((Encoding.list AnchorFind.edgeCodec).encode node.incoming).length≤
      (Encoding.node.encode node).length:=by
    have bound:=DagValidation.nodeSuffix_length_le node
    unfold DagValidation.nodeSuffix at bound
    simp only [List.length_append] at bound
    exact le_trans (Nat.le_add_left _ _) bound
  let S:=(Encoding.node.encode node).length+suffix.length+query.size+1
  have findLimit : findTime≤5000*S^3:=by
    apply findBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [List.length_append];dsimp only [S];omega) 3)
  have linear : S≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change cleanupTime≤6*((Encoding.node.encode node).length+query.size+1+2) at cleanupBound
  simp only [List.length_append] at readBound
  have execution:=reading.sequence (finding.sequence (preparing.sequence (comparing.sequence (positiveRun.sequence cleanup))))
  exact ⟨_,by change _≤8000*S^3;dsimp only [S] at findLimit linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def incidenceFile (source index query incoming parent status : List Bool) : Store 40:=
  fun r=>if r=21 then query else if r=22 then incoming else if r=34 then status
    else if r=35 then source else if r=36 then index else if r=37 then parent else []
def incidenceReadRoles : Fin 20 ↪ Fin 42:=⟨![1,34,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,35,36,0],by decide⟩
def incidenceBodyRoles : Fin 34 ↪ Fin 42 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 42=>r.val) same
def incidenceRead : Routine 40:=mapRegisters incidenceReadRoles DagParser.preservingNodeRead
def incidenceBody : Routine 40:=mapRegisters incidenceBodyRoles nodeIncidence
theorem incidenceRead_executes (source index query incoming parent : List Bool)
    (accepted : Bool) (tail : List Bool) (nodes : List Executable.Node) (position : Fin nodes.length)
    (suffix : List Bool) (input : source=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : index.length=position.val) :
    ∃ time ≤ 7000*(source.length+1)^4,
      Executes incidenceRead (incidenceFile source index query incoming parent (accepted::tail)) time
        (Function.update (incidenceFile source index query incoming parent (accepted::tail)) 0
          (Encoding.node.encode nodes[position])):=by
  let original : Store 18:=incidenceFile source index query incoming parent (accepted::tail) ∘ incidenceReadRoles
  have workspace (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    fin_cases r <;> simp_all [original,incidenceFile,incidenceReadRoles,DagParser.nodeRoles]
  obtain ⟨time,bound,run⟩:=DagParser.preservingNodeRead_get original accepted tail
    (by simp [original,incidenceFile,incidenceReadRoles]) workspace
    (by simp [original,incidenceFile,incidenceReadRoles]) nodes position suffix
    (by simpa [original,incidenceFile,incidenceReadRoles] using input)
    (by simpa [original,incidenceFile,incidenceReadRoles] using indexAt)
  have execution : Executes incidenceRead (incidenceFile source index query incoming parent (accepted::tail)) time
      (Function.update (incidenceFile source index query incoming parent (accepted::tail)) 0
        (Encoding.node.encode nodes[position])):=by
    apply relocate_executes_frame DagParser.preservingNodeRead incidenceReadRoles _ _ original _ time rfl _ _ run
    · intro r;fin_cases r <;> simp [original,incidenceReadRoles]
    · intro r outside
      have different : r≠0:=by intro same;subst r;exact outside 19 rfl
      simp [different]
  change time≤(2*index.length+3)*2029*(source.length+1)^3+6*source.length+7*index.length+14 at bound
  have count:=DagValidation.node_sequence_count_le nodes
  have indexBound : index.length ≤ source.length:=by
    rw [input,List.length_append,indexAt]
    have inside:=position.isLt
    omega
  let S:=source.length+1
  have factor : 2*index.length+3≤3*S:=by dsimp only [S];omega
  have leading : (2*index.length+3)*2029*(source.length+1)^3≤6087*S^4:=by
    calc _≤(3*S)*2029*S^3:=by gcongr
         _=_:=by ring
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨time,by change time≤7000*S^4;dsimp only [S] at leading linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def selectedIncidence : Routine 40 := sequence incidenceRead
  (sequence incidenceBody (ofProgram (ListPrograms.reverseProgram 40 32 37)))
theorem selectedIncidence_executes (source index incoming parent : List Bool)
    (query : Nat) (accepted : Bool) (tail : List Bool) (nodes : List Executable.Node)
    (position : Fin nodes.length) (suffix : List Bool)
    (input : source = Encoding.sequence Encoding.node nodes ++ suffix)
    (indexAt : index.length = position.val) :
    ∃ time ≤ 20000*(source.length+query.size+1)^4,
      Executes selectedIncidence
        (incidenceFile source index query.bits incoming parent (accepted::tail)) time
        (incidenceFile source index query.bits
          (decide (0 < Executable.countFrom nodes[position] query)::incoming)
          (decide (nodes[position].parent = some query)::parent) (accepted::tail)) := by
  let original := incidenceFile source index query.bits incoming parent (accepted::tail)
  let read := Function.update original 0 (Encoding.node.encode nodes[position])
  obtain ⟨readTime,readBound,reading⟩ := incidenceRead_executes source index query.bits incoming parent
    accepted tail nodes position suffix input indexAt
  obtain ⟨bodyTime,bodyBound,bodyRun⟩ := nodeIncidence_executes nodes[position] query [] incoming
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at bodyBound bodyRun
  let incomingBit := decide (0 < Executable.countFrom nodes[position] query)
  let parentBit := decide (nodes[position].parent = some query)
  let checked := Function.update (Function.update original 22 (incomingBit::incoming)) 32 [parentBit]
  have checking : Executes incidenceBody read bodyTime checked := by
    apply relocate_executes_frame nodeIncidence incidenceBodyRoles read checked
      (AnchorCoefficient.file (Encoding.node.encode nodes[position]) query.bits incoming [] [] [] [] [] [] [])
      _ bodyTime _ _ _ bodyRun
    · funext r
      fin_cases r <;> simp [read,original,incidenceFile,incidenceBodyRoles,AnchorCoefficient.file]
    · intro r
      fin_cases r <;> simp [checked,original,incidenceFile,incidenceBodyRoles,AnchorCoefficient.file,
        incomingBit,parentBit]
    · intro r outside
      have n0 : r ≠ 0 := by intro same;subst r;exact outside 0 rfl
      have n22 : r ≠ 22 := by intro same;subst r;exact outside 22 rfl
      have n32 : r ≠ 32 := by intro same;subst r;exact outside 32 rfl
      simp [checked,read,n0,n22,n32]
  have reversing := reverse_executes 40 32 37 (by decide) checked
  have at32 : checked 32 = [parentBit] := by simp [checked]
  have at37 : checked 37 = parent := by simp [checked,original,incidenceFile]
  rw [at32,at37] at reversing
  simp only [List.length_cons,List.length_nil,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append] at reversing
  have final : Function.update (Function.update checked 32 []) 37 (parentBit::parent) =
      incidenceFile source index query.bits (incomingBit::incoming) (parentBit::parent) (accepted::tail) := by
    funext r
    fin_cases r <;> simp [checked,original,incidenceFile]
  rw [final] at reversing
  have member := DagValidation.node_sequence_member_le nodes nodes[position]
    (List.getElem_mem position.isLt)
  have nodeBound : (Encoding.node.encode nodes[position]).length ≤ source.length := by
    rw [input,List.length_append]
    omega
  let S := source.length+query.size+1
  have readLimit : readTime ≤ 7000*S^4 := readBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4))
  have bodyLimit : bodyTime ≤ 8000*S^4 := by
    apply bodyBound.trans
    apply Nat.mul_le_mul_left
    exact (Nat.pow_le_pow_left (by dsimp only [S];omega) 3).trans
      (Nat.pow_le_pow_right (by dsimp only [S];omega) (by decide))
  have one : 1 ≤ S^4 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have execution := reading.sequence (checking.sequence reversing)
  exact ⟨_,by change _ ≤ 20000*S^4;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incidenceTableFile (source index query incoming parent status width inner outer : List Bool) : Store 44 :=
  fun r => if inside : r.val < 42 then
    incidenceFile source index query incoming parent status ⟨r.val,inside⟩
    else if r=42 then width else if r=43 then inner else if r=44 then outer else []
def incidenceSelectedRoles : Fin 42 ↪ Fin 46 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 46 => r.val) same
def incidenceSelected : Routine 44 := mapRegisters incidenceSelectedRoles selectedIncidence
def incidenceItem : Routine 44 := sequence incidenceSelected
  (DagValidation.incrementRoutine 43 0 21 1)
theorem incidenceSelected_executes (source index incoming parent statusTail width inner outer : List Bool)
    (query : Nat) (accepted : Bool) (nodes : List Executable.Node) (position : Fin nodes.length)
    (suffix : List Bool) (input : source=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : index.length=position.val) :
    ∃ time ≤ 20000*(source.length+query.size+1)^4,
      Executes incidenceSelected
        (incidenceTableFile source index query.bits incoming parent (accepted::statusTail) width inner outer) time
        (incidenceTableFile source index query.bits
          (decide (0 < Executable.countFrom nodes[position] query)::incoming)
          (decide (nodes[position].parent=some query)::parent) (accepted::statusTail) width inner outer) := by
  obtain ⟨time,bound,run⟩ := selectedIncidence_executes source index incoming parent query accepted
    statusTail nodes position suffix input indexAt
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedIncidence incidenceSelectedRoles _ _ _ _ time _ _ _ run
  · funext r
    simp [incidenceTableFile,incidenceSelectedRoles]
  · intro r
    simp [incidenceTableFile,incidenceSelectedRoles]
  · intro r outside
    have lower : ¬r.val < 42 := by
      intro inside
      exact outside ⟨r.val,inside⟩ (Fin.ext rfl)
    simp [incidenceTableFile,lower]
theorem incidenceItem_executes (source index incoming parent statusTail width inner outer : List Bool)
    (query : Nat) (accepted : Bool) (nodes : List Executable.Node) (position : Fin nodes.length)
    (suffix : List Bool) (input : source=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : index.length=position.val) :
    ∃ time ≤ 21000*(source.length+query.size+1)^4,
      Executes incidenceItem
        (incidenceTableFile source index query.bits incoming parent (accepted::statusTail) width inner outer) time
        (incidenceTableFile source index (query+1).bits
          (decide (0 < Executable.countFrom nodes[position] query)::incoming)
          (decide (nodes[position].parent=some query)::parent) (accepted::statusTail) width inner outer) := by
  obtain ⟨selectedTime,selectedBound,selecting⟩ := incidenceSelected_executes source index incoming parent
    statusTail width inner outer query accepted nodes position suffix input indexAt
  let middle := incidenceTableFile source index query.bits
    (decide (0 < Executable.countFrom nodes[position] query)::incoming)
    (decide (nodes[position].parent=some query)::parent) (accepted::statusTail) width inner outer
  obtain ⟨incrementTime,incrementBound,incrementing⟩ := DagValidation.increment_natural 43 0 21 1
    (by decide) (by decide) (by decide) middle
    (by simp [middle,incidenceTableFile,incidenceFile]) (by simp [middle,incidenceTableFile,incidenceFile])
    query (by simp [middle,incidenceTableFile,incidenceFile])
  have final : Function.update middle 21 (query+1).bits =
      incidenceTableFile source index (query+1).bits
        (decide (0 < Executable.countFrom nodes[position] query)::incoming)
        (decide (nodes[position].parent=some query)::parent) (accepted::statusTail) width inner outer := by
    funext r
    fin_cases r <;> simp [middle,incidenceTableFile,incidenceFile]
  rw [final] at incrementing
  let S := source.length+query.size+1
  have linear : S ≤ S^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have execution := selecting.sequence incrementing
  exact ⟨_,by change _ ≤ 21000*S^4;dsimp only [S] at linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incomingRowValues (node : Executable.Node) (query : Nat) : Nat → List Bool
  | 0 => []
  | count+1 => decide (0 < Executable.countFrom node query)::incomingRowValues node (query+1) count
def parentRowValues (node : Executable.Node) (query : Nat) : Nat → List Bool
  | 0 => []
  | count+1 => decide (node.parent=some query)::parentRowValues node (query+1) count
@[simp] theorem incomingRowValues_length (node : Executable.Node) (query count : Nat) :
    (incomingRowValues node query count).length=count := by
  induction count generalizing query with
  | zero => rfl
  | succ count ih => simp [incomingRowValues,ih]
@[simp] theorem parentRowValues_length (node : Executable.Node) (query count : Nat) :
    (parentRowValues node query count).length=count := by
  induction count generalizing query with
  | zero => rfl
  | succ count ih => simp [parentRowValues,ih]
theorem incidenceLoop_executes (source index incoming parent statusTail width bits outer : List Bool)
    (query : Nat) (accepted : Bool) (nodes : List Executable.Node) (position : Fin nodes.length)
    (suffix : List Bool) (input : source=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : index.length=position.val) :
    ∃ time ≤ bits.length*(21000*(source.length+query+bits.length+1)^4+2)+1,
      Executes (forEach 43 incidenceItem)
        (incidenceTableFile source index query.bits incoming parent (accepted::statusTail) width bits outer) time
        (incidenceTableFile source index (query+bits.length).bits
          ((incomingRowValues nodes[position] query bits.length).reverse++incoming)
          ((parentRowValues nodes[position] query bits.length).reverse++parent)
          (accepted::statusTail) width [] outer) := by
  induction bits generalizing query incoming parent with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (43:Fin 46) incidenceItem
      (incidenceTableFile source index query.bits incoming parent (accepted::statusTail) width [] outer)
      (by simp [incidenceTableFile])
    exact ⟨1,by simp,⟨1,_⟩,ran,halted,by simp [incomingRowValues,parentRowValues]⟩
  | cons bit bits ih =>
    let original := incidenceTableFile source index query.bits incoming parent
      (accepted::statusTail) width (bit::bits) outer
    let consumed := incidenceTableFile source index query.bits incoming parent
      (accepted::statusTail) width bits outer
    let nextIncoming := decide (0 < Executable.countFrom nodes[position] query)::incoming
    let nextParent := decide (nodes[position].parent=some query)::parent
    let middle := incidenceTableFile source index (query+1).bits nextIncoming nextParent
      (accepted::statusTail) width bits outer
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalted,bodyStore⟩ := incidenceItem_executes
      source index incoming parent statusTail width bits outer query accepted nodes position suffix input indexAt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalted,tailStore⟩ := ih nextIncoming nextParent (query+1)
    have consumedEq : Function.update original 43 bits=consumed := by
      funext r
      fin_cases r <;> simp [original,consumed,incidenceTableFile]
    have iteration := repeat_iteration (43:Fin 46) incidenceItem original bit bits
      (by simp [original,incidenceTableFile]) bodyTime bodyFinish
      (by simpa only [consumedEq] using bodyRun) bodyHalted
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalted,?_⟩
    · let S := source.length+query+(bit::bits).length+1
      have qsize : query.size ≤ query := Nat.size_le.mpr Nat.lt_two_pow_self
      have bodyLimit : bodyTime ≤ 21000*S^4 := bodyBound.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];simp only [List.length_cons];omega) 4))
      have tailSize : source.length+(query+1)+bits.length+1=S := by
        dsimp only [S];simp only [List.length_cons];omega
      rw [tailSize] at tailBound
      change bodyTime+2+tailTime ≤ (bit::bits).length*(21000*S^4+2)+1
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
    · apply tailStore.trans
      congr 1
      · congr 1; simp only [List.length_cons];omega
      · simp [incomingRowValues,nextIncoming,List.append_assoc]
      · simp [parentRowValues,nextParent,List.append_assoc]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incidenceRow : Routine 44 := sequence (ofProgram (ListPrograms.copyProgram 43 42 43 0))
  (sequence (forEach 43 incidenceItem)
    (sequence (clear 21) (pushBit 36 true)))
theorem incidenceRow_executes (source index incoming parent statusTail width outer : List Bool)
    (accepted : Bool) (nodes : List Executable.Node) (position : Fin nodes.length)
    (suffix : List Bool) (input : source=Encoding.sequence Encoding.node nodes++suffix)
    (indexAt : index.length=position.val) :
    ∃ time ≤ 30000*(source.length+width.length+1)^6,
      Executes incidenceRow
        (incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] outer) time
        (incidenceTableFile source (true::index) []
          ((incomingRowValues nodes[position] 0 width.length).reverse++incoming)
          ((parentRowValues nodes[position] 0 width.length).reverse++parent)
          (accepted::statusTail) width [] outer) := by
  let original := incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] outer
  have copying := copy_executes 43 42 43 0 (by decide) (by decide) (by decide) original
    (by simp [original,incidenceTableFile,incidenceFile])
  have w42 : original 42=width := by simp [original,incidenceTableFile]
  have w43 : original 43=[] := by simp [original,incidenceTableFile]
  rw [w42,w43,List.append_nil] at copying
  have copied : Function.update original 43 width=
      incidenceTableFile source index [] incoming parent (accepted::statusTail) width width outer := by
    funext r
    fin_cases r <;> simp [original,incidenceTableFile,incidenceFile]
  rw [copied] at copying
  obtain ⟨loopTime,loopBound,looping⟩ := incidenceLoop_executes source index incoming parent statusTail
    width width outer 0 accepted nodes position suffix input indexAt
  simp only [Nat.zero_bits,Nat.zero_add,Nat.add_zero] at looping loopBound
  let middle := incidenceTableFile source index width.length.bits
    ((incomingRowValues nodes[position] 0 width.length).reverse++incoming)
    ((parentRowValues nodes[position] 0 width.length).reverse++parent) (accepted::statusTail) width [] outer
  have clearing := clear_executes (21:Fin 46) middle
  have m21 : middle 21=width.length.bits := by simp [middle,incidenceTableFile,incidenceFile]
  rw [m21,Encoding.bits_length] at clearing
  let cleared := Function.update middle 21 []
  have pushIndex := pushBit_executes (36:Fin 46) true cleared
  have final : Function.update cleared 36 (true::cleared 36) =
      incidenceTableFile source (true::index) []
        ((incomingRowValues nodes[position] 0 width.length).reverse++incoming)
        ((parentRowValues nodes[position] 0 width.length).reverse++parent)
        (accepted::statusTail) width [] outer := by
    funext r
    fin_cases r <;> simp [cleared,middle,incidenceTableFile,incidenceFile]
  rw [final] at pushIndex
  have execution := copying.sequence (looping.sequence (clearing.sequence pushIndex))
  let S := source.length+width.length+1
  have widthBound : width.length ≤ S := by dsimp only [S];omega
  have loops : loopTime ≤ 21000*S^5+2*S+1 := by
    apply loopBound.trans
    calc width.length*(21000*S^4+2)+1 ≤ S*(21000*S^4+2)+1 := by gcongr
         _ = _ := by ring
  have power : S^5 ≤ S^6 := Nat.pow_le_pow_right (by dsimp only [S];omega) (by decide)
  have linear : S ≤ S^6 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^6 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have size : width.length.size ≤ width.length := Nat.size_le.mpr Nat.lt_two_pow_self
  exact ⟨_,by change _ ≤ 30000*S^6;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def incomingRows (nodes : List Executable.Node) (width : Nat) : List Bool :=
  nodes.flatMap (fun node => incomingRowValues node 0 width)
def parentRows (nodes : List Executable.Node) (width : Nat) : List Bool :=
  nodes.flatMap (fun node => parentRowValues node 0 width)
@[simp] theorem incomingRows_length (nodes : List Executable.Node) (width : Nat) :
    (incomingRows nodes width).length=nodes.length*width := by
  induction nodes with
  | nil => simp [incomingRows]
  | cons node nodes ih =>
    simp only [incomingRows,List.flatMap_cons,List.length_append,incomingRowValues_length,List.length_cons]
    change width+(incomingRows nodes width).length=(nodes.length+1)*width
    rw [ih]
    ring
@[simp] theorem parentRows_length (nodes : List Executable.Node) (width : Nat) :
    (parentRows nodes width).length=nodes.length*width := by
  induction nodes with
  | nil => simp [parentRows]
  | cons node nodes ih =>
    simp only [parentRows,List.flatMap_cons,List.length_append,parentRowValues_length,List.length_cons]
    change width+(parentRows nodes width).length=(nodes.length+1)*width
    rw [ih]
    ring
def incomingMatrixValues (nodes : List Executable.Node) : List Bool :=
  incomingRows nodes (nodes.length+1) ++ List.replicate (nodes.length+1) false
def parentMatrixValues (nodes : List Executable.Node) : List Bool :=
  parentRows nodes (nodes.length+1) ++ List.replicate (nodes.length+1) false
@[simp] theorem incomingMatrixValues_length (nodes : List Executable.Node) :
    (incomingMatrixValues nodes).length=(nodes.length+1)^2 := by
  simp [incomingMatrixValues]
  ring
@[simp] theorem parentMatrixValues_length (nodes : List Executable.Node) :
    (parentMatrixValues nodes).length=(nodes.length+1)^2 := by
  simp [parentMatrixValues]
  ring
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem incidenceRows_executes (source index incoming parent statusTail width bits : List Bool)
    (accepted : Bool) (prior nodes : List Executable.Node) (suffix : List Bool)
    (input : source=Encoding.sequence Encoding.node (prior++nodes)++suffix)
    (indexAt : index.length=prior.length) (counted : bits.length=nodes.length) :
    ∃ time ≤ nodes.length*(30000*(source.length+width.length+1)^6+2)+1,
      Executes (forEach 44 incidenceRow)
        (incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] bits) time
        (incidenceTableFile source (List.replicate nodes.length true++index) []
          ((incomingRows nodes width.length).reverse++incoming)
          ((parentRows nodes width.length).reverse++parent)
          (accepted::statusTail) width [] []) := by
  induction nodes generalizing prior index incoming parent bits with
  | nil =>
    have empty : bits=[] := List.length_eq_zero_iff.mp (by simpa using counted)
    subst bits
    obtain ⟨ran,halted⟩ := repeat_empty (44:Fin 46) incidenceRow
      (incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] [])
      (by simp [incidenceTableFile])
    exact ⟨1,by simp,⟨1,_⟩,ran,halted,by simp [incomingRows,parentRows]⟩
  | cons node nodes ih =>
    cases bits with
    | nil => simp at counted
    | cons bit bits =>
      let all := prior++node::nodes
      let position : Fin all.length := ⟨prior.length,by simp [all]⟩
      have selected : all[position]=node := by simp [all,position]
      let original := incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] (bit::bits)
      let consumed := incidenceTableFile source index [] incoming parent (accepted::statusTail) width [] bits
      let nextIncoming := (incomingRowValues node 0 width.length).reverse++incoming
      let nextParent := (parentRowValues node 0 width.length).reverse++parent
      obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalted,bodyStore⟩ := incidenceRow_executes
        source index incoming parent statusTail width bits accepted all position suffix input indexAt
      rw [selected] at bodyStore
      obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalted,tailStore⟩ := ih (true::index)
        nextIncoming nextParent bits (prior++[node])
        (by simpa only [List.append_assoc,List.singleton_append] using input)
        (by simp [indexAt]) (by simpa using counted)
      have consumedEq : Function.update original 44 bits=consumed := by
        funext r
        fin_cases r <;> simp [original,consumed,incidenceTableFile]
      have iteration := repeat_iteration (44:Fin 46) incidenceRow original bit bits
        (by simp [original,incidenceTableFile]) bodyTime bodyFinish
        (by simpa only [consumedEq] using bodyRun) bodyHalted
      refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalted,?_⟩
      · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      · rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
        exact tailRun
      · apply tailStore.trans
        congr 1
        · simp [List.replicate_succ',List.append_assoc]
        · simp [incomingRows,nextIncoming,List.append_assoc]
        · simp [parentRows,nextParent,List.append_assoc]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def incidenceZeroPair : Routine 44 := sequence (pushBit 22 false) (pushBit 37 false)
def incidenceOutsideStore (store : Store 44) (bits : List Bool) : Store 44 :=
  Function.update (Function.update (Function.update store 43 [])
    22 (List.replicate bits.length false++store 22))
    37 (List.replicate bits.length false++store 37)
theorem incidenceOutside_executes (store : Store 44) (bits : List Bool) (counted : store 43=bits) :
    Executes (forEach 43 incidenceZeroPair) store (5*bits.length+1) (incidenceOutsideStore store bits) := by
  induction bits generalizing store with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (43:Fin 46) incidenceZeroPair store counted
    refine ⟨⟨1,store⟩,by simpa using ran,halted,?_⟩
    funext r
    fin_cases r <;> simp [incidenceOutsideStore,counted]
  | cons bit bits ih =>
    let consumed := Function.update store 43 bits
    let middle := Function.update (Function.update consumed 22 (false::store 22)) 37 (false::store 37)
    have first := pushBit_executes (22:Fin 46) false consumed
    have second := pushBit_executes (37:Fin 46) false (Function.update consumed 22 (false::store 22))
    simp only [consumed,Function.update_of_ne (by decide : (22:Fin 46)≠43)] at first
    simp only [consumed,Function.update_of_ne (by decide : (37:Fin 46)≠22),
      Function.update_of_ne (by decide : (37:Fin 46)≠43)] at second
    obtain ⟨bodyFinish,bodyRun,bodyHalted,bodyStore⟩ := first.sequence second
    obtain ⟨tailFinish,tailRun,tailHalted,tailStore⟩ := ih middle (by simp [middle,consumed])
    have iteration := repeat_iteration (43:Fin 46) incidenceZeroPair store bit bits counted 3
      bodyFinish bodyRun bodyHalted
    have total : 5*(bit::bits).length+1=5+(5*bits.length+1) := by simp;omega
    refine ⟨tailFinish,?_,tailHalted,?_⟩
    · rw [total,Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
    · apply tailStore.trans
      funext r
      by_cases n22 : r=22 <;> by_cases n37 : r=37 <;> by_cases n43 : r=43 <;>
        simp [incidenceOutsideStore,middle,consumed,n22,n37,n43,List.replicate_succ',List.append_assoc]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def incidenceMatrix : Routine 44 := sequence (ofProgram (ListPrograms.copyProgram 43 42 44 0))
  (sequence (pushBit 42 false)
    (sequence (forEach 44 incidenceRow)
      (sequence (ofProgram (ListPrograms.copyProgram 43 42 43 0))
        (sequence (forEach 43 incidenceZeroPair)
          (sequence (ofProgram (ListPrograms.reverseProgram 44 22 0))
            (sequence (ofProgram (ListPrograms.reverseProgram 44 37 1)) (clear 36)))))))
theorem incidenceMatrix_executes (nodes : List Executable.Node) (source width : List Bool)
    (accepted : Bool) (tail suffix : List Bool)
    (input : source=Encoding.sequence Encoding.node nodes++suffix) (counted : width.length=nodes.length) :
    ∃ time ≤ 40000*(source.length+width.length+2)^8,
      Executes incidenceMatrix
        (incidenceTableFile source [] [] [] [] (accepted::tail) width [] []) time
        (Function.update (Function.update
          (incidenceTableFile source [] [] [] [] (accepted::tail) (false::width) [] [])
          0 (incomingMatrixValues nodes)) 1 (parentMatrixValues nodes)) := by
  let original := incidenceTableFile source [] [] [] [] (accepted::tail) width [] []
  have copying := copy_executes 43 42 44 0 (by decide) (by decide) (by decide) original
    (by simp [original,incidenceTableFile,incidenceFile])
  have a42 : original 42=width := by simp [original,incidenceTableFile]
  have a44 : original 44=[] := by simp [original,incidenceTableFile]
  rw [a42,a44,List.append_nil] at copying
  let copied := Function.update original 44 width
  have extending := pushBit_executes (42:Fin 46) false copied
  have c42 : copied 42=width := by simp [copied,a42]
  rw [c42] at extending
  have prepared : Function.update copied 42 (false::width)=
      incidenceTableFile source [] [] [] [] (accepted::tail) (false::width) [] width := by
    funext r
    fin_cases r <;> simp [copied,original,incidenceTableFile,incidenceFile]
  rw [prepared] at extending
  obtain ⟨rowTime,rowBound,rows⟩ := incidenceRows_executes source [] [] [] tail (false::width) width
    accepted [] nodes suffix (by simpa using input) rfl counted
  simp only [List.append_nil,List.length_cons,counted] at rows rowBound
  let scanned := incidenceTableFile source (List.replicate nodes.length true) []
    (incomingRows nodes (nodes.length+1)).reverse (parentRows nodes (nodes.length+1)).reverse
    (accepted::tail) (false::width) [] []
  have outsideCopy := copy_executes 43 42 43 0 (by decide) (by decide) (by decide) scanned
    (by simp [scanned,incidenceTableFile,incidenceFile])
  have s42 : scanned 42=false::width := by simp [scanned,incidenceTableFile]
  have s43 : scanned 43=[] := by simp [scanned,incidenceTableFile]
  rw [s42,s43,List.append_nil] at outsideCopy
  let ready := Function.update scanned 43 (false::width)
  have outside := incidenceOutside_executes ready (false::width) (by simp [ready])
  let completed := incidenceOutsideStore ready (false::width)
  have inAt : completed 22=(incomingMatrixValues nodes).reverse := by
    simp [completed,incidenceOutsideStore,ready,scanned,incidenceTableFile,incidenceFile,
      incomingMatrixValues,counted]
  have parentAt : completed 37=(parentMatrixValues nodes).reverse := by
    simp [completed,incidenceOutsideStore,ready,scanned,incidenceTableFile,incidenceFile,
      parentMatrixValues,counted]
  have zeroAt : completed 0=[] := by
    simp [completed,incidenceOutsideStore,ready,scanned,incidenceTableFile,incidenceFile]
  have reverseIncoming := reverse_executes 44 22 0 (by decide) completed
  rw [inAt,zeroAt,List.reverse_reverse,List.append_nil,List.length_reverse,incomingMatrixValues_length]
    at reverseIncoming
  let incomingDone := Function.update (Function.update completed 22 []) 0 (incomingMatrixValues nodes)
  have reverseParent := reverse_executes 44 37 1 (by decide) incomingDone
  have ip37 : incomingDone 37=(parentMatrixValues nodes).reverse := by simp [incomingDone,parentAt]
  have ip1 : incomingDone 1=[] := by
    simp [incomingDone,completed,incidenceOutsideStore,ready,scanned,incidenceTableFile,incidenceFile]
  rw [ip37,ip1,List.reverse_reverse,List.append_nil,List.length_reverse,parentMatrixValues_length]
    at reverseParent
  let matrices := Function.update (Function.update incomingDone 37 []) 1 (parentMatrixValues nodes)
  have clearing := clear_executes (36:Fin 46) matrices
  have atIndex : matrices 36=List.replicate nodes.length true := by
    simp [matrices,incomingDone,completed,incidenceOutsideStore,ready,scanned,incidenceTableFile,incidenceFile]
  rw [atIndex,List.length_replicate] at clearing
  have final : Function.update matrices 36 []=
      Function.update (Function.update
        (incidenceTableFile source [] [] [] [] (accepted::tail) (false::width) [] [])
        0 (incomingMatrixValues nodes)) 1 (parentMatrixValues nodes) := by
    funext r
    fin_cases r <;> simp [matrices,incomingDone,completed,incidenceOutsideStore,ready,scanned,
      incidenceTableFile,incidenceFile]
  rw [final] at clearing
  have execution := copying.sequence (extending.sequence (rows.sequence (outsideCopy.sequence
    (outside.sequence (reverseIncoming.sequence (reverseParent.sequence clearing))))))
  let S := source.length+width.length+2
  have nodeBound : nodes.length ≤ S := by dsimp only [S];omega
  have square : (nodes.length+1)^2 ≤ S^8 := by
    exact (Nat.pow_le_pow_left (by dsimp only [S];omega) 2).trans
      (Nat.pow_le_pow_right (by dsimp only [S];omega) (by decide))
  have rowLimit : rowTime ≤ 30000*S^7+2*S+1 := by
    have base : source.length+(nodes.length+1)+1=S := by dsimp only [S];omega
    rw [base] at rowBound
    apply rowBound.trans
    calc nodes.length*(30000*S^6+2)+1 ≤ S*(30000*S^6+2)+1 := by gcongr
         _ = _ := by ring
  have power : S^7 ≤ S^8 := Nat.pow_le_pow_right (by dsimp only [S];omega) (by decide)
  have linear : S ≤ S^8 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^8 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 40000*S^8;simp only [List.length_cons];omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck.GraphExpr
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
inductive Expr (arity : Nat) where
  | constant : Bool → Expr arity
  | atom : Fin arity → Expr arity
  | binary : BooleanFold.Kind → Expr arity → Expr arity → Expr arity
  deriving Repr
variable {arity : Nat}
def eval (values : Fin arity → Bool) : Expr arity → Bool
  | .constant bit=>bit
  | .atom index=>values index
  | .binary kind left right=>BooleanFold.operation kind (eval values left) (eval values right)
def cost : Expr arity → Nat
  | .constant _=>1
  | .atom _=>4
  | .binary _ left right=>cost left+cost right+5
variable {registers : Nat}
def combine (kind : BooleanFold.Kind) (output : Fin (registers+2)) : Routine registers where
  states:=5
  code control:=match control.val with
    | 0=>.pop output 1 1 2
    | 1=>.pop output (BooleanFold.pushState (BooleanFold.operation kind false false))
        (BooleanFold.pushState (BooleanFold.operation kind false false))
        (BooleanFold.pushState (BooleanFold.operation kind true false))
    | 2=>.pop output (BooleanFold.pushState (BooleanFold.operation kind false true))
        (BooleanFold.pushState (BooleanFold.operation kind false true))
        (BooleanFold.pushState (BooleanFold.operation kind true true))
    | 3=>.push output false 5
    | 4=>.push output true 5
    | _=>.halt
theorem combine_executes (kind : BooleanFold.Kind) (output : Fin (registers+2))
    (store : Store registers) (first second : Bool) (tail : List Bool)
    (content : store output=second::first::tail) :
    Executes (combine kind output) store 3
      (Function.update store output (BooleanFold.operation kind first second::tail)):=by
  refine ⟨⟨5,Function.update store output (BooleanFold.operation kind first second::tail)⟩,?_,rfl,rfl⟩
  cases kind <;> cases first <;> cases second <;>
    simp [Machine.run,step,combine,program,content,BooleanFold.pushState,
      BooleanFold.operation,Function.update_idem]
def compile (flags : Fin arity → Fin (registers+2)) (output : Fin (registers+2)) :
    Expr arity → Routine registers
  | .constant bit=>pushBit output bit
  | .atom index=>branchRead (flags index) (pushBit output true) (pushBit output false)
  | .binary kind left right=>sequence (compile flags output left)
      (sequence (compile flags output right) (combine kind output))
theorem compile_executes (flags : Fin arity → Fin (registers+2))
    (output : Fin (registers+2)) (separate : ∀i,flags i≠output)
    (expression : Expr arity) (values : Fin arity → Bool)
    (store : Store registers) (tails : Fin arity → List Bool)
    (contents : ∀i,store (flags i)=values i::tails i) :
    Executes (compile flags output expression) store (cost expression)
      (Function.update store output (eval values expression::store output)):=by
  induction expression generalizing store with
  | constant bit=>exact pushBit_executes output bit store
  | atom index=>
    apply branchRead_executes (flags index) (pushBit output true) (pushBit output false)
      (values index) (tails index) store _ 1 (contents index)
    cases answer : values index <;> simp only [eval,answer,Bool.false_eq_true,if_false,if_true]
    all_goals exact pushBit_executes output _ store
  | binary kind left right ihLeft ihRight=>
    have first:=ihLeft store contents
    let pushed:=Function.update store output (eval values left::store output)
    have second:=ihRight pushed (by intro i;simp [pushed,Function.update_of_ne (separate i),contents i])
    have leftAt : pushed output=eval values left::store output:=by simp [pushed]
    rw [leftAt] at second
    let read:=Function.update pushed output (eval values right::eval values left::store output)
    have combined:=combine_executes kind output read (eval values left) (eval values right)
      (store output) (by simp [read])
    have final : Function.update read output (BooleanFold.operation kind (eval values left) (eval values right)::store output)=
        Function.update store output (BooleanFold.operation kind (eval values left) (eval values right)::store output):=by
      simp [read,pushed]
    rw [final] at combined
    convert first.sequence (second.sequence combined) using 1 <;> first | rfl | (simp only [cost];omega)
def arc : Expr 12:=
  .binary .disjunction
    (.binary .disjunction
      (.binary .disjunction
        (.binary .conjunction (.atom 0) (.binary .conjunction (.atom 4)
          (.binary .conjunction (.atom 10) (.atom 6))))
        (.binary .conjunction (.atom 1)
          (.binary .conjunction (.atom 3) (.atom 11))))
      (.binary .conjunction (.atom 2)
        (.binary .conjunction (.atom 4) (.atom 8))))
    (.binary .conjunction (.atom 1) (.binary .conjunction (.atom 5)
      (.binary .disjunction (.atom 7) (.atom 9))))
def active : Expr 3:=.binary .disjunction
  (.binary .disjunction (.atom 0) (.atom 1)) (.atom 2)
theorem eval_arc (values : Fin 12 → Bool) : eval values arc=(
    (values 0 && values 4 && (values 10 && values 6)) ||
    (values 1 && values 3 && values 11) ||
    (values 2 && values 4 && values 8) ||
    (values 1 && values 5 && (values 7 || values 9))):=by
  simp only [arc,eval,BooleanFold.operation,Bool.and_assoc]
theorem eval_active (values : Fin 3 → Bool) : eval values active=(values 0 || values 1 || values 2):=rfl
example : cost arc=121:=by decide
example : cost active=22:=by decide
end Counting.StackMachine.RealizabilityCheck.GraphExpr
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
def complement (program : Program) : Program :=
  { program with accept := fun control => !program.accept control }
def complementConfig {program : Program} (config : Config program) : Config (complement program) :=
  ⟨config.control, config.tape⟩
theorem complement_step (program : Program) (config : Config program) :
    step (complement program) (complementConfig config) = (step program config).map complementConfig := by
  simp only [step, complement, complementConfig, Option.map_map]
  rfl
theorem complement_run (program : Program) (steps : Nat) (config : Config program) :
    run (step (complement program)) steps (complementConfig config) =
      (run (step program) steps config).map complementConfig :=
  (run_simulation _ _ _ (fun config => (complement_step program config).symm) steps config).symm
theorem complement_halts {program : Program} {input : List Bool} {steps : Nat} {output : Config program}
    (halted : HaltsAt program input steps output) :
    HaltsAt (complement program) input steps (complementConfig output) := by
  constructor
  · change run (step (complement program)) steps (complementConfig (initial program input)) = _
    rw [complement_run, halted.1]
    rfl
  · rw [complement_step, halted.2]
    rfl
theorem complement_accepts {program : Program} {input : List Bool} {steps : Nat} {output : Config program}
    (halted : HaltsAt program input steps output) :
    Accepts (complement program) input ↔ ¬ Accepts program input := by
  rw [accepts_iff_of_halts (complement_halts halted), accepts_iff_of_halts halted]
  change (!program.accept output.control) = true ↔ ¬ program.accept output.control = true
  cases program.accept output.control <;> decide
end Counting.Machine
namespace Counting.Complexity
open Machine
theorem RunsIn.complement {program : Program} {bound : Nat → Nat} (total : RunsIn program bound) :
    RunsIn (Machine.complement program) bound := by
  intro input
  obtain ⟨steps, output, cost, halted⟩ := total input
  exact ⟨steps, complementConfig output, cost, complement_halts halted⟩
theorem DecidesIn.complement {program : Program} {language : Language} {bound : Nat → Nat}
    (decides : DecidesIn program language bound) :
    DecidesIn (Machine.complement program) languageᶜ bound := by
  refine ⟨decides.1.complement, ?_⟩
  intro input
  obtain ⟨_, _, _, halted⟩ := decides.1 input
  rw [complement_accepts halted, decides.2 input]
  rfl
theorem P.complement {language : Language} (member : P language) : P languageᶜ := by
  obtain ⟨program, coefficient, exponent, decides⟩ := member
  exact ⟨Machine.complement program, coefficient, exponent, decides.complement⟩
theorem P_complement_iff (language : Language) : P languageᶜ ↔ P language := by
  constructor
  · intro member
    simpa only [compl_compl] using member.complement
  · exact P.complement
theorem NP_complement_iff (language : Language) : NP languageᶜ ↔ coNP language := Iff.rfl
theorem coNP_complement_iff (language : Language) : coNP languageᶜ ↔ NP language := by
  simp only [coNP, compl_compl]
theorem ManyOnePoly.complement {source target : Language} (reduction : ManyOnePoly source target) :
    ManyOnePoly sourceᶜ targetᶜ := by
  obtain ⟨function, program, coefficient, exponent, computes, correct⟩ := reduction
  exact ⟨function, program, coefficient, exponent, computes, fun input => not_congr (correct input)⟩
theorem ManyOnePoly_complement_iff (source target : Language) :
    ManyOnePoly sourceᶜ targetᶜ ↔ ManyOnePoly source target := by
  constructor
  · intro reduction
    simpa only [compl_compl] using reduction.complement
  · exact ManyOnePoly.complement
theorem NPHard.complement {language : Language} (hard : NPHard language) : coNPHard languageᶜ := by
  intro source sourceMember
  have reduction := hard sourceᶜ sourceMember
  simpa only [compl_compl] using reduction.complement
theorem coNPHard.complement {language : Language} (hard : coNPHard language) : NPHard languageᶜ := by
  intro source sourceMember
  have reduction := hard sourceᶜ ((coNP_complement_iff source).mpr sourceMember)
  simpa only [compl_compl] using reduction.complement
theorem NPComplete.complement {language : Language} (complete : NPComplete language) :
    coNPComplete languageᶜ :=
  ⟨(coNP_complement_iff language).mpr complete.1, complete.2.complement⟩
theorem coNPComplete.complement {language : Language} (complete : coNPComplete language) :
    NPComplete languageᶜ := ⟨complete.1, complete.2.complement⟩
end Counting.Complexity
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Complexity
open Machine
def compositionCoefficient (c d j : Nat) : Nat := c + 2 + d * (c + 2) ^ j
def compositionExponent (k j : Nat) : Nat := (k + 1) * (j + 1)
theorem polynomial_composition_bound (n m c k d j : Nat)
    (length : m ≤ n + polynomial c k n + 1) :
    polynomial c k n + 1 + polynomial d j m ≤
      polynomial (compositionCoefficient c d j) (compositionExponent k j) n := by
  have basePositive : 0 < n + 1 := by omega
  have base : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_pow (by omega)
  have power : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right basePositive (by omega)
  have one : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ basePositive
  have middle : m + 1 ≤ (c + 2) * (n + 1) ^ (k + 1) := by
    unfold polynomial at length
    nlinarith [Nat.mul_le_mul_left c power]
  have exponent₁ : k + 1 ≤ compositionExponent k j := by unfold compositionExponent; nlinarith
  have exponent₂ : (k + 1) * j ≤ compositionExponent k j := by unfold compositionExponent; nlinarith
  have firstPower := Nat.pow_le_pow_right basePositive exponent₁
  have secondPower := Nat.pow_le_pow_right basePositive exponent₂
  have firstBound : polynomial c k n + 1 ≤ (c + 2) * (n + 1) ^ compositionExponent k j := by
    unfold polynomial
    nlinarith [Nat.mul_le_mul_left c (power.trans firstPower)]
  have secondBound : polynomial d j m ≤ d * (c + 2) ^ j * (n + 1) ^ compositionExponent k j := by
    unfold polynomial
    calc
      d * (m + 1) ^ j ≤ d * ((c + 2) * (n + 1) ^ (k + 1)) ^ j :=
        Nat.mul_le_mul_left d (Nat.pow_le_pow_left middle j)
      _ = d * (c + 2) ^ j * (n + 1) ^ ((k + 1) * j) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ secondPower
  unfold polynomial compositionCoefficient
  unfold polynomial at firstBound secondBound
  nlinarith
theorem ComputesCleanIn.compose {first second : Program} {f g : Word → Word} {c k d j : Nat}
    (firstComputes : ComputesCleanIn first f (polynomial c k))
    (secondComputes : ComputesCleanIn second g (polynomial d j)) :
    ComputesCleanIn (Machine.compose first second) (g ∘ f)
      (polynomial (compositionCoefficient c d j) (compositionExponent k j)) := by
  intro input
  obtain ⟨firstSteps, firstOutput, firstCost, firstHalts, firstTape⟩ := firstComputes input
  obtain ⟨secondSteps, secondOutput, secondCost, secondHalts, secondTape⟩ := secondComputes (f input)
  obtain ⟨output, halted, tape⟩ := Machine.compose_halts firstHalts firstTape secondHalts
  refine ⟨firstSteps + 1 + secondSteps, output, ?_, halted, tape.trans secondTape⟩
  have bound := polynomial_composition_bound input.length (f input).length c k d j
    (firstComputes.output_length input)
  omega
theorem ManyOnePoly.trans {first middle last : Language}
    (left : ManyOnePoly first middle) (right : ManyOnePoly middle last) : ManyOnePoly first last := by
  obtain ⟨f, firstProgram, c, k, firstComputes, firstCorrect⟩ := left
  obtain ⟨g, secondProgram, d, j, secondComputes, secondCorrect⟩ := right
  exact ⟨g ∘ f, Machine.compose firstProgram secondProgram, compositionCoefficient c d j,
    compositionExponent k j, firstComputes.compose secondComputes,
    fun input => (firstCorrect input).trans (secondCorrect (f input))⟩
theorem ComputesCleanIn.decides {first second : Program} {f : Word → Word} {language : Language}
    {c k d j : Nat} (computes : ComputesCleanIn first f (polynomial c k))
    (decides : DecidesIn second language (polynomial d j)) :
    DecidesIn (Machine.compose first second) {input | f input ∈ language}
      (polynomial (compositionCoefficient c d j) (compositionExponent k j)) := by
  have execution (input : Word) : ∃ steps output,
      steps ≤ polynomial (compositionCoefficient c d j) (compositionExponent k j) input.length ∧
      HaltsAt (Machine.compose first second) input steps output ∧
      ((Machine.compose first second).accept output.control = true ↔ f input ∈ language) := by
    obtain ⟨a, firstOutput, cost₁, halted₁, tape₁⟩ := computes input
    obtain ⟨b, secondOutput, cost₂, halted₂⟩ := decides.1 (f input)
    obtain ⟨output, halted, _, acceptance⟩ := compose_halts_with_accept halted₁ tape₁ halted₂
    refine ⟨a + 1 + b, output, ?_, halted, ?_⟩
    · have bound := polynomial_composition_bound input.length (f input).length c k d j
        (computes.output_length input)
      omega
    · rw [acceptance, ← accepts_iff_of_halts halted₂]
      exact decides.2 (f input)
  constructor
  · intro input
    obtain ⟨steps, output, cost, halted, _⟩ := execution input
    exact ⟨steps, output, cost, halted⟩
  · intro input
    obtain ⟨_, _, _, halted, correct⟩ := execution input
    rw [accepts_iff_of_halts halted]
    exact correct
theorem P.of_reduction {source target : Language} (reduction : ManyOnePoly source target)
    (decidableTarget : P target) : P source := by
  obtain ⟨f, firstProgram, c, k, computes, correct⟩ := reduction
  obtain ⟨secondProgram, d, j, decides⟩ := decidableTarget
  have pullback := computes.decides decides
  have same : {input | f input ∈ target} = source := by
    ext input
    exact (correct input).symm
  rw [same] at pullback
  exact ⟨Machine.compose firstProgram secondProgram, compositionCoefficient c d j,
    compositionExponent k j, pullback⟩
def identityProgram : Program where
  states := 0
  code _ _ := none
  accept _ := true
theorem identity_computes : ComputesCleanIn identityProgram id (polynomial 1 0) := by
  intro input
  refine ⟨0, initial identityProgram input, by simp [polynomial], ⟨rfl, rfl⟩, ?_⟩
  exact Tape.denotes_ofWord _
theorem ManyOnePoly.refl (language : Language) : ManyOnePoly language language :=
  ⟨id, identityProgram, 1, 0, identity_computes, fun _ => Iff.rfl⟩
theorem NPHard.of_reduction {source target : Language} (hard : NPHard source)
    (reduction : ManyOnePoly source target) : NPHard target :=
  fun language member => (hard language member).trans reduction
theorem coNPHard.of_reduction {source target : Language} (hard : coNPHard source)
    (reduction : ManyOnePoly source target) : coNPHard target :=
  fun language member => (hard language member).trans reduction
end Counting.Complexity
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
def booleanDecision : Program where
  states := 2
  code state symbol := if state.val=0 then
    some (if symbol=.one then 1 else 2,.write symbol) else none
  accept state := state==1
def booleanDecisionOutput (input : List Bool) : Config booleanDecision :=
  ⟨if input.headD false then 1 else 2,(initial booleanDecision input).tape⟩
theorem booleanDecision_halts (input : List Bool) : HaltsAt booleanDecision input 1 (booleanDecisionOutput input) := by
  cases input with
  | nil => exact ⟨rfl,rfl⟩
  | cons bit rest => cases bit <;> exact ⟨rfl,rfl⟩
theorem booleanDecision_accept (input : List Bool) :
    booleanDecision.accept (booleanDecisionOutput input).control=input.headD false := by
  cases input with
  | nil => rfl
  | cons bit rest => cases bit <;> rfl
theorem booleanDecision_decides : Complexity.DecidesIn booleanDecision {input | input.headD false=true}
    (Complexity.polynomial 1 0) := by
  constructor
  · intro input
    exact ⟨1,booleanDecisionOutput input,by simp [Complexity.polynomial],booleanDecision_halts input⟩
  · intro input
    rw [accepts_iff_of_halts (booleanDecision_halts input),booleanDecision_accept]
    rfl
end Counting.Machine
namespace Counting.Complexity
theorem ComputesCleanIn.boolean_decides {program : Machine.Program} {predicate : Word→Bool} {c k : Nat}
    (computes : ComputesCleanIn program (fun input => [predicate input]) (polynomial c k)) :
    DecidesIn (Machine.compose program Machine.booleanDecision) {input | predicate input=true}
      (polynomial (compositionCoefficient c 1 0) (compositionExponent k 0)) :=
  computes.decides Machine.booleanDecision_decides
end Counting.Complexity
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
def KnowsOrder (ell n : Nat) {t : Nat} (H : FullHistory t) : Prop :=
  ∀ N, Realizable ell N H → N = n
theorem knowsOrder_iff_singleton {ell n t : Nat} {H : FullHistory t}
    (actual : Realizable ell n H) :
    KnowsOrder ell n H ↔ spectrum ell H = {n} := by
  constructor
  · intro known
    ext N
    constructor
    · exact fun realized => Set.mem_singleton_iff.mpr (known N realized)
    · intro member
      have equal := Set.mem_singleton_iff.mp member
      exact equal ▸ actual
  · intro singleton N realized
    have member : N ∈ spectrum ell H := realized
    rw [singleton] at member
    exact Set.mem_singleton_iff.mp member
theorem knowsOrder_iff_atMostOne {ell n t : Nat} {H : FullHistory t}
    (actual : Realizable ell n H) :
    KnowsOrder ell n H ↔ AtMostOneVista ell H := by
  constructor
  · intro known N first M second
    exact (known N first).trans (known M second).symm
  · intro unique N realized
    exact unique realized actual
noncomputable def encodedSpectrum (ell : Nat) (vista : Executable.Vista) : Set Nat :=
  if vista.valid then spectrum ell vista.denotes else ∅
theorem encodedSpectrum_invalid (ell : Nat) (vista : Executable.Vista)
    (invalid : vista.valid = false) : encodedSpectrum ell vista = ∅ := by
  simp [encodedSpectrum, invalid]
theorem encodedSpectrum_valid (ell : Nat) (vista : Executable.Vista)
    (valid : vista.valid = true) : encodedSpectrum ell vista = spectrum ell vista.denotes := by
  simp [encodedSpectrum, valid]
theorem encodedSpectrum_unique_iff_knows (ell n : Nat) (vista : Executable.Vista)
    (valid : vista.valid = true) (actual : Realizable ell n vista.denotes) :
    (encodedSpectrum ell vista).Subsingleton ↔ KnowsOrder ell n vista.denotes := by
  rw [encodedSpectrum_valid ell vista valid]
  exact (knowsOrder_iff_atMostOne actual).symm
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
def orderWitness : Codec (Nat × List Nat) := product natural (list natural)
def twoOrderWitness : Codec ((Nat × List Nat) × (Nat × List Nat)) := product orderWitness orderWitness
theorem orderWitness_length (order : Nat) (counts : List Nat) :
    (orderWitness.encode (order, counts)).length =
      (2 * order.size + 1) + ((list natural).encode counts).length := by
  simp only [orderWitness, product, List.length_append, natural_length]
theorem orderWitness_bound (v : Vista) (weights : Array Nat) (ell order L : Nat)
    (accepted : RealizabilityVerifier.verify v weights ell order = true)
    (nodes : v.nodes.size ≤ L) (orderBits : order.size ≤ 2 * (L + 1) ^ 2 + 1) :
    (orderWitness.encode (order, weights.toList)).length ≤ 10 * (L + 1) ^ 3 := by
  have counts := natural_list_length_le weights.toList order (accepted_counts_le v weights ell order accepted)
  have size := ((RealizabilityVerifier.verify_iff_certificate v weights ell order).mp accepted).2.1
  simp only [Array.length_toList, size] at counts
  have header : v.nodes.size.size ≤ v.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have product := Nat.mul_le_mul nodes (show 2 * order.size + 1 ≤ 4 * (L + 1) ^ 2 + 3 by omega)
  rw [orderWitness_length]
  nlinarith [Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2)]
theorem twoOrderWitness_length (first second : Nat × List Nat) :
    (twoOrderWitness.encode (first, second)).length =
      (orderWitness.encode first).length + (orderWitness.encode second).length := by
  simp only [twoOrderWitness, product, List.length_append]
theorem vista_complement_encoded_witnesses (v : Vista) (valid : v.valid = true) (ell : Nat)
    (negative : ¬ Realizability.AtMostOneVista ell v.denotes) :
    ∃ first second : Nat, ∃ firstCounts secondCounts : Array Nat,
      first ≠ second ∧
      RealizabilityVerifier.verify v firstCounts ell first = true ∧
      RealizabilityVerifier.verify v secondCounts ell second = true ∧
      first.size ≤ 2 * ((vistaInput.encode (v, ell)).length + 1) ^ 2 + 1 ∧
      second.size ≤ 2 * ((vistaInput.encode (v, ell)).length + 1) ^ 2 + 1 ∧
      (twoOrderWitness.encode ((first, firstCounts.toList), (second, secondCounts.toList))).length ≤
        20 * ((vistaInput.encode (v, ell)).length + 1) ^ 3 := by
  obtain ⟨depth, nodes, labels⟩ := vistaInput_parameters v valid ell
  obtain ⟨first, second, k₁, k₂, different, cert₁, cert₂, bits₁, bits₂, _, _⟩ :=
    Realizability.vista_complement_polynomial_witnesses ell (v.node v.bottom).level v.denotes
      (vistaInput.encode (v, ell)).length depth nodes labels negative
  let firstCounts := RealizabilityVerifier.encodeCounts v k₁
  let secondCounts := RealizabilityVerifier.encodeCounts v k₂
  have accepted₁ : RealizabilityVerifier.verify v firstCounts ell first = true :=
    RealizabilityVerifier.verify_encodeCounts v valid ell first k₁ cert₁
  have accepted₂ : RealizabilityVerifier.verify v secondCounts ell second = true :=
    RealizabilityVerifier.verify_encodeCounts v valid ell second k₂ cert₂
  have stored : v.nodes.size ≤ (vistaInput.encode (v, ell)).length := by
    rw [vistaInput_length]
    exact (vista_nodes_le_length v).trans (Nat.le_add_right _ _)
  have bound₁ := orderWitness_bound v firstCounts ell first _ accepted₁ stored bits₁
  have bound₂ := orderWitness_bound v secondCounts ell second _ accepted₂ stored bits₂
  refine ⟨first, second, firstCounts, secondCounts, different, accepted₁, accepted₂, bits₁, bits₂, ?_⟩
  rw [twoOrderWitness_length]
  omega
theorem twoOrderWitness_sound (v : Vista) (ell first second : Nat) (firstCounts secondCounts : Array Nat)
    (different : first ≠ second)
    (accepted₁ : RealizabilityVerifier.verify v firstCounts ell first = true)
    (accepted₂ : RealizabilityVerifier.verify v secondCounts ell second = true) :
    ¬ Realizability.AtMostOneVista ell v.denotes :=
  (Realizability.not_atMostOne_iff_two ell v.denotes).mpr
    ⟨first, second, different, RealizabilityVerifier.verify_sound v firstCounts ell first accepted₁,
      RealizabilityVerifier.verify_sound v secondCounts ell second accepted₂⟩
def verifyTwoOrders (v : Vista) (ell : Nat) (witness : (Nat × List Nat) × (Nat × List Nat)) : Bool :=
  witness.1.1 != witness.2.1 &&
    RealizabilityVerifier.verify v witness.1.2.toArray ell witness.1.1 &&
    RealizabilityVerifier.verify v witness.2.2.toArray ell witness.2.1
theorem verifyTwoOrders_iff (v : Vista) (ell : Nat) (witness : (Nat × List Nat) × (Nat × List Nat)) :
    verifyTwoOrders v ell witness = true ↔
      witness.1.1 ≠ witness.2.1 ∧
      RealizabilityVerifier.verify v witness.1.2.toArray ell witness.1.1 = true ∧
      RealizabilityVerifier.verify v witness.2.2.toArray ell witness.2.1 = true := by
  simp only [verifyTwoOrders, Bool.and_eq_true, bne_iff_ne, and_assoc]
theorem verifyTwoOrders_sound (v : Vista) (ell : Nat) (witness : (Nat × List Nat) × (Nat × List Nat))
    (accepted : verifyTwoOrders v ell witness = true) :
    v.valid = true ∧ ¬ Realizability.AtMostOneVista ell v.denotes := by
  obtain ⟨different, first, second⟩ := (verifyTwoOrders_iff v ell witness).mp accepted
  exact ⟨((RealizabilityVerifier.verify_iff_certificate _ _ _ _).mp first).1,
    twoOrderWitness_sound _ _ _ _ _ _ different first second⟩
def binaryComplementVerifier (input witness : List Bool) : Bool :=
  match vistaInput.decodeExact input, twoOrderWitness.decodeExact witness with
  | some (v, ell), some certificate => verifyTwoOrders v ell certificate
  | _, _ => false
theorem binaryComplementVerifier_sound (input witness : List Bool)
    (accepted : binaryComplementVerifier input witness = true) :
    ∃ v ell, vistaInput.encode (v, ell) = input ∧ v.valid = true ∧
      ¬ Realizability.AtMostOneVista ell v.denotes := by
  unfold binaryComplementVerifier at accepted
  cases decoded : vistaInput.decodeExact input with
  | none => simp only [decoded, Bool.false_eq_true] at accepted
  | some pair =>
      rcases pair with ⟨v, ell⟩
      cases certificate : twoOrderWitness.decodeExact witness with
      | none => simp only [decoded, certificate, Bool.false_eq_true] at accepted
      | some value =>
          simp only [decoded, certificate] at accepted
          exact ⟨v, ell, (vistaInput.decodeExact_iff _ _).mp decoded,
            verifyTwoOrders_sound v ell value accepted⟩
theorem binaryComplementVerifier_complete (v : Vista) (valid : v.valid = true) (ell : Nat)
    (negative : ¬ Realizability.AtMostOneVista ell v.denotes) :
    ∃ witness : List Bool,
      binaryComplementVerifier (vistaInput.encode (v, ell)) witness = true ∧
      witness.length ≤ 20 * ((vistaInput.encode (v, ell)).length + 1) ^ 3 := by
  obtain ⟨first, second, firstCounts, secondCounts, different, accepted₁, accepted₂, _, _, bound⟩ :=
    vista_complement_encoded_witnesses v valid ell negative
  let certificate := ((first, firstCounts.toList), (second, secondCounts.toList))
  refine ⟨twoOrderWitness.encode certificate, ?_, bound⟩
  rw [binaryComplementVerifier,
    (vistaInput.decodeExact_iff _ _).mpr rfl, (twoOrderWitness.decodeExact_iff _ _).mpr rfl]
  apply (verifyTwoOrders_iff v ell certificate).mpr
  exact ⟨different, by simpa only [certificate, Array.toArray_toList] using accepted₁,
    by simpa only [certificate, Array.toArray_toList] using accepted₂⟩
noncomputable def binaryVistaSpectrum (input : List Bool) : Set Nat :=
  match vistaInput.decodeExact input with
  | none => ∅
  | some (v, ell) => Realizability.encodedSpectrum ell v
def BinaryAtMostOneVista (input : List Bool) : Prop := (binaryVistaSpectrum input).Subsingleton
theorem encodedSpectrum_not_unique (v : Vista) (ell : Nat) :
    ¬ (Realizability.encodedSpectrum ell v).Subsingleton ↔
      v.valid = true ∧ ¬ Realizability.AtMostOneVista ell v.denotes := by
  by_cases valid : v.valid = true
  · rw [Realizability.encodedSpectrum_valid ell v valid]
    simp only [Realizability.AtMostOneVista, valid, true_and]
  · rw [Realizability.encodedSpectrum_invalid ell v (Bool.eq_false_iff.mpr valid)]
    simp only [Set.subsingleton_empty, not_true_eq_false, valid, Bool.false_eq_true, false_and]
theorem binaryComplementVerifier_sound_unique (input witness : List Bool)
    (accepted : binaryComplementVerifier input witness = true) : ¬ BinaryAtMostOneVista input := by
  obtain ⟨v, ell, same, valid, negative⟩ := binaryComplementVerifier_sound input witness accepted
  subst input
  change ¬ (binaryVistaSpectrum (vistaInput.encode (v, ell))).Subsingleton
  rw [binaryVistaSpectrum, (vistaInput.decodeExact_iff _ _).mpr rfl]
  exact (encodedSpectrum_not_unique v ell).mpr ⟨valid, negative⟩
theorem binaryVista_complement_iff (input : List Bool) :
    ¬ BinaryAtMostOneVista input ↔ ∃ witness : List Bool,
      witness.length ≤ 20 * (input.length + 1) ^ 3 ∧
      binaryComplementVerifier input witness = true := by
  constructor
  · intro negative
    unfold BinaryAtMostOneVista binaryVistaSpectrum at negative
    cases decoded : vistaInput.decodeExact input with
    | none => simp only [decoded, Set.subsingleton_empty, not_true_eq_false] at negative
    | some pair =>
        rcases pair with ⟨v, ell⟩
        simp only [decoded] at negative
        obtain ⟨valid, multiple⟩ := (encodedSpectrum_not_unique v ell).mp negative
        obtain ⟨witness, accepted, bound⟩ := binaryComplementVerifier_complete v valid ell multiple
        have same := (vistaInput.decodeExact_iff _ _).mp decoded
        rw [same] at accepted bound
        exact ⟨witness, bound, accepted⟩
  · rintro ⟨witness, _, accepted⟩
    exact binaryComplementVerifier_sound_unique input witness accepted
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.VistaComplement
open EncodingPrograms
def inputParser : VerifiedParser 15 0 1 2 (Executable.Vista×Nat) Encoding.vistaInput :=
  DagParser.vista.product (by decide) (by decide) (by decide) DagParser.natural
def orderParser : VerifiedParser 15 0 1 2 (Nat×List Nat) Encoding.orderWitness :=
  DagParser.natural.product (by decide) (by decide) (by decide) DagParser.naturals
def witnessParser : VerifiedParser 15 0 1 2 ((Nat×List Nat)×(Nat×List Nat)) Encoding.twoOrderWitness :=
  orderParser.product (by decide) (by decide) (by decide) orderParser
theorem inputParser_computes : ComputesIn inputParser.recognition.program
    (fun input=>[(Encoding.vistaInput.decodeExact input).isSome])
    (Complexity.polynomial (inputParser.coefficient+20) (max 1 inputParser.exponent)) := by
  exact inputParser.recognition_computes
theorem witnessParser_computes : ComputesIn witnessParser.recognition.program
    (fun input=>[(Encoding.twoOrderWitness.decodeExact input).isSome])
    (Complexity.polynomial (witnessParser.coefficient+20) (max 1 witnessParser.exponent)) :=
  witnessParser.recognition_computes
theorem inputParser_exponent : max 1 inputParser.exponent ≤ 25 := by decide
theorem witnessParser_exponent : max 1 witnessParser.exponent ≤ 25 := by decide
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def initialCode (leader:Bool) : List Bool := Encoding.vista.encode (Executable.initialVista leader)
theorem initialCode_length (leader:Bool) : (initialCode leader).length=9 := by cases leader <;> decide
def initialItem : Routine 1 := branchRoutine 0
  (prepend 1 (initialCode true).reverse) (prepend 1 (initialCode false).reverse)
def initialItemStore (store:Store 1) (leader:Bool) (suffix:List Bool) : Store 1 :=
  Function.update (Function.update store 0 suffix) 1 ((initialCode leader).reverse++store 1)
theorem initialItem_executes (store:Store 1) (leader:Bool) (suffix:List Bool)
    (source:store 0=leader::suffix) :
    Executes initialItem store 19 (initialItemStore store leader suffix) := by
  have emitting:=prepend_executes (1:Fin 3) (initialCode leader).reverse (Function.update store 0 suffix)
  simp only [List.length_reverse,initialCode_length,Function.update_of_ne (by decide : (1:Fin 3)≠0)] at emitting
  cases leader with
  | false => exact branch_executes_false (0:Fin 3) _ _ store _ suffix 18 source emitting
  | true => exact branch_executes_true (0:Fin 3) _ _ store _ suffix 18 source emitting
def initialValuesStore (store:Store 1) (leaders suffix:List Bool) : Store 1 :=
  Function.update (Function.update (Function.update store 0 suffix) 2 [])
    1 ((Encoding.sequence Encoding.vista (leaders.map Executable.initialVista)).reverse++store 1)
theorem initialValues_executes (leaders suffix:List Bool) (store:Store 1)
    (source:store 0=leaders++suffix) (counter:store 2=List.replicate leaders.length true) :
    Executes (forEach 2 initialItem) store (21*leaders.length+1) (initialValuesStore store leaders suffix) := by
  induction leaders generalizing store with
  | nil =>
    obtain ⟨ran,halted⟩:=repeat_empty (2:Fin 3) initialItem store (by simpa using counter)
    have final:initialValuesStore store [] suffix=store:=by
      funext r
      fin_cases r <;> simp_all [initialValuesStore,Encoding.sequence]
    exact ⟨⟨1,store⟩,ran,halted,final.symm⟩
  | cons leader leaders ih =>
    let consumed:=Function.update store 2 (List.replicate leaders.length true)
    obtain ⟨body,bodyRun,bodyHalted,bodyStore⟩:=initialItem_executes consumed leader (leaders++suffix)
      (by simpa [consumed] using source)
    let middle:=initialItemStore consumed leader (leaders++suffix)
    obtain ⟨finish,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,initialItemStore]) (by simp [middle,initialItemStore,consumed])
    have firstRun:=repeat_iteration (2:Fin 3) initialItem store true (List.replicate leaders.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter) 19 body bodyRun bodyHalted
    have final:initialValuesStore middle leaders suffix=initialValuesStore store (leader::leaders) suffix:=by
      funext r
      fin_cases r <;> simp [initialValuesStore,middle,initialItemStore,consumed,Encoding.sequence,initialCode,List.append_assoc]
    refine ⟨finish,?_,tailHalted,tailStore.trans final⟩
    rw [show 21*(leader::leaders).length+1=(19+2)+(21*leaders.length+1) by simp;omega,
      Machine.run_add,firstRun,Option.bind_some,bodyStore]
    exact tailRun
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkRecognition
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def leaderItem : Routine 2 := branchRoutine 0
  (sequence (pushBit 2 true) (pushBit 3 true)) (pushBit 2 false)
def leaderItemStore (store : Store 2) (bit : Bool) (suffix : List Bool) : Store 2 :=
  Function.update (Function.update (Function.update store 0 suffix) 2 (bit::store 2))
    3 (if bit then true::store 3 else store 3)
theorem leaderItem_executes (store : Store 2) (bit : Bool) (suffix : List Bool)
    (source : store 0=bit::suffix) :
    Executes leaderItem store (2+2*(if bit then 1 else 0))
      (leaderItemStore store bit suffix) := by
  cases bit with
  | false =>
    have result := branch_executes_false (0:Fin 4)
      (sequence (pushBit 2 true) (pushBit 3 true)) (pushBit 2 false)
      store _ suffix 1 source (pushBit_executes 2 false (Function.update store 0 suffix))
    have final : Function.update (Function.update store 0 suffix) 2 (false::store 2)=
        leaderItemStore store false suffix := by
      funext i
      fin_cases i <;> simp [leaderItemStore]
    simp only [Function.update_of_ne (by decide : (2:Fin 4)≠0)] at result
    rw [final] at result
    exact result
  | true =>
    have first := pushBit_executes (2:Fin 4) true (Function.update store 0 suffix)
    have second := pushBit_executes (3:Fin 4) true
      (Function.update (Function.update store 0 suffix) 2 (true::store 2))
    have result := branch_executes_true (0:Fin 4)
      (sequence (pushBit 2 true) (pushBit 3 true)) (pushBit 2 false)
      store _ suffix 3 source (by simpa using first.sequence second)
    simpa [leaderItem,leaderItemStore] using result
def leaderScan : Routine 2 := forEach 1 leaderItem
def leaderScanStore (store : Store 2) (values suffix : List Bool) : Store 2 :=
  Function.update (Function.update (Function.update (Function.update store 0 suffix) 1 [])
    2 (values.reverse++store 2)) 3 (List.replicate (values.count true) true++store 3)
theorem leaderScan_executes (values suffix : List Bool) (store : Store 2)
    (source : store 0=values++suffix) (counter : store 1=List.replicate values.length true) :
    Executes leaderScan store (4*values.length+2*values.count true+1)
      (leaderScanStore store values suffix) := by
  induction values generalizing store with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (1:Fin 4) leaderItem store (by simpa using counter)
    have final : leaderScanStore store [] suffix=store := by
      funext i
      fin_cases i <;> simp_all [leaderScanStore]
    exact ⟨⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit values ih =>
    let consumed := Function.update store 1 (List.replicate values.length true)
    obtain ⟨body,bodyRun,bodyHalted,bodyStore⟩ := leaderItem_executes consumed bit (values++suffix)
      (by simpa [consumed] using source)
    let middle := leaderItemStore consumed bit (values++suffix)
    obtain ⟨finish,tailRun,tailHalted,tailStore⟩ := ih middle
      (by simp [middle,leaderItemStore]) (by simp [middle,leaderItemStore,consumed])
    have firstRun := repeat_iteration (1:Fin 4) leaderItem store true
      (List.replicate values.length true) (by simpa only [List.length_cons,List.replicate_succ] using counter)
      (2+2*(if bit then 1 else 0)) body bodyRun bodyHalted
    change Machine.run (step leaderScan.program) _ _ = _ at firstRun
    have final : leaderScanStore middle values suffix=leaderScanStore store (bit::values) suffix := by
      funext i
      fin_cases i <;> cases bit <;>
        simp [leaderScanStore,middle,leaderItemStore,consumed,List.replicate_succ',List.append_assoc]
    have total : 4*(bit::values).length+2*(bit::values).count true+1=
        (2+2*(if bit then 1 else 0)+2)+(4*values.length+2*values.count true+1) := by
      cases bit <;> simp <;> omega
    refine ⟨finish,?_,tailHalted,tailStore.trans final⟩
    rw [total,Machine.run_add,firstRun,Option.bind_some,bodyStore]
    exact tailRun
theorem leaderScan_cost_le (values : List Bool) :
    4*values.length+2*values.count true+1 ≤ 6*values.length+1 := by
  have := List.count_le_length (a:=true) (l:=values)
  omega
end Counting.StackMachine.NetworkRecognition
end
section
namespace Counting.StackMachine.NetworkVista.Reader
open EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def parserRoles : Fin 17 ↪ Fin 21 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 21=>r.val) equal
variable {α : Type} {codec : Encoding.Codec α}
  (parser : VerifiedParser 15 0 1 2 α codec)
def wideParser : VerifiedParser 19 0 1 2 α codec := parser.relabel parserRoles
def preservingRead : Routine 19 :=
  sequence (ofProgram (ListPrograms.copyProgram 18 17 0 3))
    (sequence (ofProgram (ListPrograms.copyProgram 18 18 20 3))
      (sequence ((wideParser parser).read 20)
        (sequence (clear 0) (ofProgram (ListPrograms.reverseProgram 19 2 19)))))
def preservingStore (store : Store 19) (accepted : Bool) (tail : List Bool)
    (effect : ParseEffect) : Store 19 :=
  Function.update (Function.update store 1 ((accepted && effect.accepted)::tail)) 19 effect.code
theorem preservingRead_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail)
    (workspaceEmpty : ∀ r : Fin 17,r≠1 → store (parserRoles r)=[])
    (outputEmpty : store 19=[]) (scratchEmpty : store 20=[]) :
    ∃ time ≤ (2*(store 18).length+3)*(Complexity.polynomial parser.coefficient parser.exponent (store 17).length)+
        6*(store 17).length+7*(store 18).length+14,
      Executes (preservingRead parser) store time
        (preservingStore store accepted tail (readEffect parser.effect (store 18).length (store 17))) := by
  have empty0 : store 0=[]:=workspaceEmpty 0 (by decide)
  have empty2 : store 2=[]:=workspaceEmpty 2 (by decide)
  have empty3 : store 3=[]:=workspaceEmpty 3 (by decide)
  have empty20 : store 20=[]:=scratchEmpty
  have copySource:=copy_executes 18 17 0 3 (by decide) (by decide) (by decide) store empty3
  rw [empty0,List.append_nil] at copySource
  let sourceCopied:=Function.update store 0 (store 17)
  have copyIndex:=copy_executes 18 18 20 3 (by decide) (by decide) (by decide) sourceCopied
    (by simp [sourceCopied,empty3])
  have indexSource : sourceCopied 18=store 18:=by simp [sourceCopied]
  have indexTarget : sourceCopied 20=[]:=by simp [sourceCopied,empty20]
  rw [indexSource,indexTarget,List.append_nil] at copyIndex
  let copied:=Function.update sourceCopied 20 (store 18)
  have copiedSource : copied 0=store 17:=by simp [copied,sourceCopied]
  have copiedIndex : copied 20=store 18:=by simp [copied]
  have copiedStatus : copied 1=accepted::tail:=by simp [copied,sourceCopied,statusEq]
  have copiedOutput : copied 2=[]:=by simp [copied,sourceCopied,empty2]
  have work (r : Fin 21) (member : r∈(wideParser parser).work) : copied r=[] := by
    change r∈parser.work.map parserRoles at member
    obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp member
    obtain ⟨i0,i1,_⟩:=parser.separate i inside
    have r0 : parserRoles i≠0:=by intro h;apply i0;exact parserRoles.injective h
    have r20 : parserRoles i≠20:=by
      intro h
      have value:=congrArg (fun r:Fin 21=>r.val) h
      change i.val=20 at value
      have:=i.isLt
      omega
    simp only [copied,sourceCopied,Function.update_of_ne r0,Function.update_of_ne r20]
    exact workspaceEmpty i i1
  obtain ⟨readTime,readBound,readRun⟩:=(wideParser parser).read_executes (by decide) (by decide) (by decide)
    20 (by decide) (by decide) (by decide) (by
      intro present
      obtain ⟨i,_,same⟩:=Finset.mem_map.mp present
      have value:=congrArg (fun r:Fin 21=>r.val) same
      change i.val=20 at value
      have:=i.isLt
      omega) (store 18) copied accepted tail copiedStatus
    work copiedOutput copiedIndex (store 17).length (by rw [copiedSource])
  rw [copiedSource] at readRun
  let effect:=readEffect parser.effect (store 18).length (store 17)
  let parsed:=parseStore 0 1 2 (Function.update copied 20 []) accepted tail effect
  have parsedSource : parsed 0=effect.suffix:=by simp [parsed,parseStore]
  have parsedOutput : parsed 2=effect.code.reverse:=by
    simp [parsed,parseStore,copied,sourceCopied,empty2]
  have parsedTarget : parsed 19=[]:=by simp [parsed,parseStore,copied,sourceCopied,outputEmpty]
  have clearing:=clear_executes 0 parsed
  rw [parsedSource] at clearing
  have reversing:=reverse_executes 19 2 19 (by decide) (Function.update parsed 0 [])
  have reverseSource : Function.update parsed 0 [] 2=effect.code.reverse:=by simp [parsedOutput]
  have reverseTarget : Function.update parsed 0 [] 19=[]:=by simp [parsedTarget]
  rw [reverseSource,reverseTarget,List.length_reverse,List.reverse_reverse,List.append_nil] at reversing
  have composed:=copySource.sequence (copyIndex.sequence (readRun.sequence (clearing.sequence reversing)))
  have resultEq : Function.update (Function.update (Function.update parsed 0 []) 2 []) 19 effect.code=
      preservingStore store accepted tail effect := by
    funext r
    by_cases r0 : r=0
    · subst r; simp [preservingStore,empty0]
    · by_cases r1 : r=1
      · subst r; simp [parsed,parseStore,preservingStore]
      · by_cases r2 : r=2
        · subst r; simp [preservingStore,empty2]
        · by_cases r20 : r=20
          · subst r; simp [parsed,parseStore,preservingStore,empty20]
          · by_cases r19 : r=19
            · subst r; simp [preservingStore]
            · simp [parsed,parseStore,preservingStore,copied,sourceCopied,r0,r1,r2,r20,r19]
  rw [resultEq] at composed
  refine ⟨_,?_,composed⟩
  have suffixBound:=parser.read_suffix_le (store 18).length (store 17)
  have codeBound:=parser.read_code_le (store 18).length (store 17)
  change effect.code.length≤(Complexity.polynomial parser.coefficient parser.exponent (store 17).length) at codeBound
  change readTime≤(store 18).length*(2*((Complexity.polynomial parser.coefficient parser.exponent (store 17).length))+2)+
    (Complexity.polynomial parser.coefficient parser.exponent (store 17).length)+4 at readBound
  change effect.suffix.length≤(store 17).length at suffixBound
  nlinarith
theorem preservingRead_get (store : Store 19) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail)
    (workspaceEmpty : ∀ r : Fin 17,r≠1 → store (parserRoles r)=[])
    (outputEmpty : store 19=[]) (scratchEmpty : store 20=[]) (values : List α) (index : Fin values.length)
    (suffix : List Bool) (sourceEq : store 17=Encoding.sequence codec values++suffix)
    (indexEq : (store 18).length=index.val) :
    ∃ time ≤ (2*(store 18).length+3)*(Complexity.polynomial parser.coefficient parser.exponent (store 17).length)+
        6*(store 17).length+7*(store 18).length+14,
      Executes (preservingRead parser) store time (Function.update store 19 (codec.encode values[index])) := by
  obtain ⟨time,bounded,executed⟩:=preservingRead_executes parser store accepted tail statusEq workspaceEmpty outputEmpty scratchEmpty
  rw [sourceEq,indexEq,parser.read_get] at executed
  have same : preservingStore store accepted tail
      ⟨Encoding.sequence codec (values.drop (index.val+1))++suffix,
        codec.encode values[index],true⟩=
      Function.update store 19 (codec.encode values[index]) := by
    simp only [preservingStore,Bool.and_true,←statusEq,Function.update_eq_self]
  rw [same] at executed
  exact ⟨time,bounded,executed⟩
end Counting.StackMachine.NetworkVista.Reader
end
section
namespace Counting.StackMachine.NetworkVista.Forward
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def parserRoles : Fin 17 ↪ Fin 20 where
  toFun i:=if i=0 then 17 else ⟨i.val,by have:=i.isLt;omega⟩
  inj':=by
    intro a b same
    by_cases a0:a=0 <;> by_cases b0:b=0
    · simp_all
    · subst a
      simp only [ite_true,if_neg b0] at same
      have value:=congrArg (fun r:Fin 20=>r.val) same
      change 17=b.val at value
      have:=b.isLt
      omega
    · subst b
      simp only [ite_true,if_neg a0] at same
      have value:=congrArg (fun r:Fin 20=>r.val) same
      change a.val=17 at value
      have:=a.isLt
      omega
    · simp only [if_neg a0,if_neg b0] at same
      exact Fin.ext (congrArg (fun r:Fin 20=>r.val) same)
variable {α:Type} {codec:Encoding.Codec α} (parser:VerifiedParser 15 0 1 2 α codec)
def wideParser : VerifiedParser 18 17 1 2 α codec := parser.relabel parserRoles
def parseForward : Routine 18 := sequence (wideParser parser).routine
  (ofProgram (ListPrograms.reverseProgram 18 2 19))
def forwardStore (store:Store 18) (accepted:Bool) (tail:List Bool) (effect:ParseEffect) : Store 18 :=
  Function.update (Function.update (Function.update store 17 effect.suffix)
    1 ((accepted && effect.accepted)::tail)) 19 effect.code
theorem parseForward_executes (store:Store 18) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail)
    (work:∀r∈(wideParser parser).work,store r=[])
    (e2:store 2=[]) (e19:store 19=[]) :
    ∃time ≤ 3*Complexity.polynomial parser.coefficient parser.exponent (store 17).length+2,
      Executes (parseForward parser) store time
        (forwardStore store accepted tail (parser.effect (store 17))) := by
  obtain ⟨time,bound,run⟩:=(wideParser parser).executes store accepted tail status work
  let effect:=parser.effect (store 17)
  let parsed:=parseStore 17 1 2 store accepted tail effect
  have reversing:=reverse_executes 18 (2:Fin 20) 19 (by decide) parsed
  rw [show parsed 2=effect.code.reverse by simp [parsed,parseStore,e2],
    show parsed 19=[] by simp [parsed,parseStore,e19],List.append_nil,List.reverse_reverse,List.length_reverse] at reversing
  have final:Function.update (Function.update parsed 2 []) 19 effect.code=
      forwardStore store accepted tail effect:=by
    funext r
    by_cases n1:r=1 <;> by_cases n2:r=2 <;> by_cases n17:r=17 <;> by_cases n19:r=19 <;>
      simp [parsed,parseStore,forwardStore,n1,n2,n17,n19,e2]
  rw [final] at reversing
  have codeBound:=parser.code_le (store 17)
  change effect.code.length≤ _ at codeBound
  change time≤ Complexity.polynomial parser.coefficient parser.exponent (store 17).length at bound
  exact ⟨time+1+(2*effect.code.length+1),by omega,run.sequence reversing⟩
theorem parseForward_canonical (store:Store 18) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail)
    (work:∀r∈(wideParser parser).work,store r=[])
    (e2:store 2=[]) (e19:store 19=[]) (value:α) (suffix:List Bool)
    (source:store 17=codec.encode value++suffix) :
    ∃time ≤ 3*Complexity.polynomial parser.coefficient parser.exponent (store 17).length+2,
      Executes (parseForward parser) store time
        (Function.update (Function.update store 17 suffix) 19 (codec.encode value)) := by
  obtain ⟨time,bound,run⟩:=parseForward_executes parser store accepted tail status work e2 e19
  rw [source,parser.roundtrip] at run
  refine ⟨time,bound,?_⟩
  simpa only [forwardStore,Bool.and_true,←status,
    Function.update_comm (by decide : (17:Fin 20)≠1),Function.update_eq_self] using run
end Counting.StackMachine.NetworkVista.Forward
end


