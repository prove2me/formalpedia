-- Prove2me | Definitions.hex_f1.hex_98.Def_ADDN_A09_038
-- name    : ADDN_A09_038
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:29:07.610229+00:00
-- url     : https://prove2.me/theorems/f19843e9-4285-5880-91cf-fa2e2fe86a52
-- title:
--   ADDN library part A09_038
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagImportBudgetBounds`, `Counting.StackDagCanonicalCommitLoop`, `Counting.StackDagCanonicalCommitLoopSize`, `Counting.StackDagCanonicalCommitLoopBounds`, `Counting.StackDagCanonicalCommitLoopPolynomial` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A08_037`, `Definitions.Def_ADDN_A08_040`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_46.hex_71.Def_ADDN_A08_037
import Definitions.hex_59.hex_6c.Def_ADDN_A08_040

section
namespace Counting.StackMachine.DagUpdate.Import
open EncodingPrograms
set_option backward.isDefEq.respectTransparency false
private theorem intern_query_length_le (pool : Array Executable.Node) (node : Executable.Node) :
    (Encoding.node.encode node).length ≤
      ((Encoding.array Encoding.node).encode (Executable.intern pool node).1).length := by
  let result:=Executable.intern pool node
  have inside : result.2 < result.1.size:=Executable.intern_index_lt pool node
  have equal:=Executable.intern_node pool node
  have member : node∈result.1.toList := by
    apply List.mem_iff_getElem.mpr
    refine ⟨result.2,by simpa only [Array.length_toList] using inside,?_⟩
    change result.1[result.2]?.getD default=node at equal
    simp only [Array.getElem?_eq_getElem inside,Option.getD_some] at equal
    simpa only [Array.getElem_toList] using equal
  exact Encoding.array_member_length_le _ _ _ member
theorem stepBudget_cap (mapping : Array Nat) (pool : Array Executable.Node)
    (node : Executable.Node) (sourceLength cap : Nat) (positive : 1 ≤ cap)
    (mappingBound : ((Encoding.array Encoding.natural).encode mapping).length ≤ cap)
    (poolBound : ((Encoding.array Encoding.node).encode pool).length ≤ cap)
    (nodeBound : (Encoding.node.encode node).length ≤ cap)
    (sourceBound : sourceLength ≤ cap)
    (nextPoolBound : ((Encoding.array Encoding.node).encode
      (Executable.intern pool (Executable.referenceMap mapping node)).1).length ≤ cap)
    (nextMappingBound : ((Encoding.array Encoding.natural).encode
      (mapping.push (Executable.intern pool (Executable.referenceMap mapping node)).2)).length ≤ cap) :
    stepBudget mapping pool node sourceLength ≤ 100000000000000*cap^7 := by
  let result:=Executable.intern pool (Executable.referenceMap mapping node)
  let M:=((Encoding.array Encoding.natural).encode mapping).length
  let P:=((Encoding.array Encoding.node).encode pool).length
  let Q:=(Encoding.node.encode (Executable.referenceMap mapping node)).length
  let R:=((Encoding.array Encoding.node).encode result.1).length
  let I:=result.2.size
  let T:=((Encoding.array Encoding.natural).encode (mapping.push result.2)).length
  have queryBound : Q ≤ cap:= (intern_query_length_le pool (Executable.referenceMap mapping node)).trans nextPoolBound
  have indexInside : result.2 < result.1.size:=Executable.intern_index_lt pool (Executable.referenceMap mapping node)
  have resultCount : result.1.size ≤ R:=Encoding.array_size_le_length _ _
    (fun n _=>Encoding.node_positive_length n)
  have indexBound : I ≤ cap :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans
      ((Nat.le_of_lt indexInside).trans (resultCount.trans nextPoolBound))
  have mappingCount : mapping.size ≤ cap :=
    (Encoding.array_size_le_length Encoding.natural mapping (by intro n _;rw [Encoding.natural_length];omega)).trans mappingBound
  have appendBound:=appendCanonicalBudget_polynomial Encoding.natural mapping.toList result.2
  simp only [Array.length_toList,Encoding.natural_length] at appendBound
  change appendCanonicalBudget Encoding.natural mapping.toList result.2 ≤
    200*(mapping.size+M+(2*I+1)+1)^2 at appendBound
  have appendPower:=Nat.pow_le_pow_left
    (show mapping.size+M+(2*I+1)+1 ≤ 6*cap by dsimp only [M,I] at *;omega) 2
  have parsePower:=Nat.pow_le_pow_left (show sourceLength+1 ≤ 2*cap by omega) 3
  have mapPower:=Nat.pow_le_pow_left
    (show (Encoding.node.encode node).length+M+1 ≤ 3*cap by dsimp only [M];omega) 7
  have internPower:=Nat.pow_le_pow_left
    (show P+Q+1 ≤ 3*cap by dsimp only [P] at *;omega) 4
  have two : cap^2 ≤ cap^7:=Nat.pow_le_pow_right positive (by decide)
  have three : cap^3 ≤ cap^7:=Nat.pow_le_pow_right positive (by decide)
  have four : cap^4 ≤ cap^7:=Nat.pow_le_pow_right positive (by decide)
  have linear : cap ≤ cap^7:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ cap^7:=Nat.one_le_pow _ _ positive
  simp only [stepBudget,mapInternBudget,commitBudget,List.length_nil,Encoding.bits_length]
  change 2100*(sourceLength+1)^3+
    (30000000000*((Encoding.node.encode node).length+0+M+1)^7+
      8000*(P+Q+1)^4+12*0+12*M+7*Q+6*P+6*R+6*I+43)+
    (appendCanonicalBudget Encoding.natural mapping.toList result.2+7*I+M+P+6*T+6*R+24)+2 ≤ _
  change M ≤ cap at mappingBound
  change P ≤ cap at poolBound
  change R ≤ cap at nextPoolBound
  change T ≤ cap at nextMappingBound
  nlinarith only [appendBound,appendPower,parsePower,mapPower,internPower,two,three,four,
    linear,one,mappingBound,poolBound,queryBound,indexBound,nextPoolBound,nextMappingBound]
def importStepCoefficient : Nat:=100000000000000*20^7
theorem stepBudget_prefix (pool : Array Executable.Node) (nodes : List Executable.Node)
    (index sourceLength : Nat) (inside : index < nodes.length) :
    stepBudget (Executable.importPrefixState pool nodes index).2
      (Executable.importPrefixState pool nodes index).1 nodes[index] sourceLength ≤
        importStepCoefficient*(((Encoding.array Encoding.node).encode pool).length+
          ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1)^14 := by
  let state:=Executable.importPrefixState pool nodes index
  obtain ⟨K,hK⟩ : ∃ K,K=((Encoding.array Encoding.node).encode pool).length+
    ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1:=⟨_,rfl⟩
  rw [← hK]
  let cap:=20*K^2
  have positive : 1 ≤ K := by omega
  have linear : K ≤ K^2:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^2:=Nat.one_le_pow _ _ positive
  have positiveCap : 1 ≤ cap := by dsimp only [cap];omega
  have old:=Executable.importPrefix_encoded_polynomial pool nodes index
  have next:=Executable.importPrefix_encoded_polynomial pool nodes (index+1)
  have base : ((Encoding.array Encoding.node).encode pool).length+
      ((Encoding.list Encoding.node).encode nodes).length+1 ≤ K := by omega
  have power:=Nat.pow_le_pow_left base 2
  have oldPool : ((Encoding.array Encoding.node).encode state.1).length ≤ cap := by
    exact old.1.trans (Nat.mul_le_mul_left 20 power)
  have oldMapping : ((Encoding.array Encoding.natural).encode state.2).length ≤ cap := by
    have bound:=old.2.trans (Nat.mul_le_mul_left 10 power)
    change ((Encoding.array Encoding.natural).encode state.2).length ≤ 10*K^2 at bound
    change _ ≤ 20*K^2
    omega
  have successor : Executable.importPrefixState pool nodes (index+1)=
      Executable.importStep state nodes[index] := by
    simp only [Executable.importPrefixState,List.take_succ_eq_append_getElem inside,List.foldl_append,
      List.foldl_cons,List.foldl_nil]
    rfl
  have nextPool : ((Encoding.array Encoding.node).encode
      (Executable.intern state.1 (Executable.referenceMap state.2 nodes[index])).1).length ≤ cap := by
    simpa only [successor,Executable.importStep] using next.1.trans (Nat.mul_le_mul_left 20 power)
  have nextMapping : ((Encoding.array Encoding.natural).encode
      (state.2.push (Executable.intern state.1 (Executable.referenceMap state.2 nodes[index])).2)).length ≤ cap := by
    have bound:=next.2.trans (Nat.mul_le_mul_left 10 power)
    rw [successor] at bound
    change ((Encoding.array Encoding.natural).encode
      (state.2.push (Executable.intern state.1 (Executable.referenceMap state.2 nodes[index])).2)).length ≤ 10*K^2 at bound
    change _ ≤ 20*K^2
    omega
  have nodeSize : (Encoding.node.encode nodes[index]).length ≤
      ((Encoding.list Encoding.node).encode nodes).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray] using
      Encoding.array_member_length_le Encoding.node nodes.toArray nodes[index]
        (by simpa only [List.toList_toArray] using List.getElem_mem inside)
  have nodeCap : (Encoding.node.encode nodes[index]).length ≤ cap := by
    dsimp only [cap]
    omega
  have sourceCap : sourceLength ≤ cap := by dsimp only [cap];omega
  have bounded:=stepBudget_cap state.2 state.1 nodes[index] sourceLength cap positiveCap
    oldMapping oldPool nodeCap sourceCap nextPool nextMapping
  calc
    _ ≤ 100000000000000*cap^7 := bounded
    _ = importStepCoefficient*K^14 := by dsimp only [cap,importStepCoefficient];ring
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def commitHeaderRoles : FullListWorkspace 79 :=
  ⟨![92,81,2,3,93,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def commitHeader : Routine 94 := readListHeader 79 commitHeaderRoles
theorem commitHeader_executes (store : Store 94) (records : List Sort.Record) (suffix : List Bool)
    (source : store 92=(Encoding.list Sort.recordCodec).encode records++suffix)
    (status : store 81=[true])
    (empty : ∀ r : Fin 96,(2 ≤ r.val ∧ r.val ≤ 16) ∨ r=93 → store r=[]) :
    ∃ time ≤ 1820*((store 92).length+1)^3,
      Executes commitHeader store time
        (Function.update (Function.update store 92 (Encoding.sequence Sort.recordCodec records++suffix))
          93 (List.replicate records.length true)) := by
  apply readListHeader_canonical 79 commitHeaderRoles store true [] status _ Sort.recordCodec _ records suffix source
  · intro r member
    fin_cases r <;> simp_all [commitHeaderRoles]
  · intro record
    simp only [Sort.recordCodec,Encoding.product,List.length_append,Encoding.natural_length]
    omega
def commitRecords : Routine 94 := sequence commitHeader commitLoop
theorem commitRecords_executes (store : Store 94) (state : Executable.CanonicalState)
    (records : List Sort.Record) (suffix : List Bool)
    (inside : ∀ record∈records,record.1 < state.2.size)
    (source : store 92=(Encoding.list Sort.recordCodec).encode records++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (status : store 81=[true]) (counterEmpty : store 93=[]) (empty : CommitScratch store) :
    ∃ time ≤ 1820*((store 92).length+1)^3+1+commitLoopBudget state records suffix,
      Executes commitRecords store time (commitLoopResult store state records suffix) := by
  obtain ⟨th,bh,rh⟩ := commitHeader_executes store records suffix source status (by
    intro r eligible
    rcases eligible with ⟨lo,hi⟩|rfl
    · apply empty r (by omega)
      · intro same;subst r;norm_num at lo
      · intro same;subst r;norm_num at hi
    · exact counterEmpty)
  let ready := Function.update (Function.update store 92 (Encoding.sequence Sort.recordCodec records++suffix))
    93 (List.replicate records.length true)
  have readyEmpty : CommitScratch ready := by
    intro r small n1 n64
    have n92 : r≠92 := by intro same;subst r;norm_num at small
    have n93 : r≠93 := by intro same;subst r;norm_num at small
    simp [ready,n92,n93,empty r small n1 n64]
  obtain ⟨tl,bl,rl⟩ := commitLoop_executes ready state records suffix inside
    (by simp [ready]) (by simp [ready,mappingAt]) (by simp [ready,poolAt])
    (by simp [ready,status]) (by simp [ready]) readyEmpty
  have final : commitLoopResult ready state records suffix=commitLoopResult store state records suffix := by
    funext r
    by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r92 : r=92 <;>
      by_cases r93 : r=93 <;> simp [commitLoopResult,ready,r1,r64,r92,r93]
  rw [final] at rl
  exact ⟨_,by omega,rh.sequence rl⟩
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
open Executable
theorem commitRecord_pool_payload (state : CanonicalState) (record : Sort.Record) :
    (Encoding.sequence Encoding.node (commitRecord state record).1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+(Sort.recordCodec.encode record).length := by
  unfold commitRecord intern
  split
  · exact Nat.le_add_right _ _
  · simp only [Array.toList_push,Encoding.sequence_length,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    simp only [Sort.recordCodec,Encoding.product,List.length_append]
    omega
theorem commitFold_bounds (state : CanonicalState) (records : List Sort.Record) (width : Nat)
    (capacity : state.1.size+records.length ≤ width) :
    (records.foldl commitRecord state).1.size ≤ state.1.size+records.length ∧
    (Encoding.sequence Encoding.node (records.foldl commitRecord state).1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+(Encoding.sequence Sort.recordCodec records).length ∧
    ((Encoding.array Encoding.natural).encode (records.foldl commitRecord state).2).length ≤
      ((Encoding.array Encoding.natural).encode state.2).length+records.length*(2*width+1) := by
  induction records generalizing state with
  | nil => simp [Encoding.sequence]
  | cons record records ih =>
    have added := intern_size_le_succ state.1 record.2
    have nextCapacity : (commitRecord state record).1.size+records.length ≤ width := by
      simp only [List.length_cons] at capacity
      change (intern state.1 record.2).1.size+records.length ≤ width
      omega
    obtain ⟨count,payload,mapping⟩ := ih (commitRecord state record) nextCapacity
    have nodePayload := commitRecord_pool_payload state record
    have index := intern_index_lt state.1 record.2
    have bits : (intern state.1 record.2).2.size ≤ width :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by
        simp only [List.length_cons] at capacity
        omega)
    have replace := Encoding.naturalArray_setIfInBounds_length state.2 record.1 (intern state.1 record.2).2
    change ((Encoding.array Encoding.natural).encode (commitRecord state record).2).length ≤
      ((Encoding.array Encoding.natural).encode state.2).length+2*(intern state.1 record.2).2.size+1 at replace
    simp only [List.foldl_cons,List.length_cons,Encoding.sequence,List.length_append]
    change (records.foldl commitRecord (commitRecord state record)).1.size ≤ state.1.size+ (records.length+1) ∧ _
    have sizeNext : (commitRecord state record).1.size ≤ state.1.size+1 := added
    constructor
    · omega
    constructor
    · omega
    · nlinarith only [mapping,replace,bits]
def commitInputSize (state : CanonicalState) (records : List Sort.Record) (suffix : List Bool) : Nat :=
  ((Encoding.array Encoding.node).encode state.1).length+
    ((Encoding.array Encoding.natural).encode state.2).length+
    ((Encoding.list Sort.recordCodec).encode records).length+suffix.length+1
theorem record_positive_length (record : Sort.Record) : 1 ≤ (Sort.recordCodec.encode record).length := by
  simp only [Sort.recordCodec,Encoding.product,List.length_append,Encoding.natural_length]
  omega
theorem commitPrefix_encoded_bounds (state : CanonicalState) (records visited rest : List Sort.Record)
    (suffix : List Bool) (partition : visited++rest=records) :
    let next := visited.foldl commitRecord state
    ((Encoding.array Encoding.node).encode next.1).length ≤ 10*(commitInputSize state records suffix)^2 ∧
    ((Encoding.array Encoding.natural).encode next.2).length ≤ 10*(commitInputSize state records suffix)^2 := by
  let K := commitInputSize state records suffix
  let width := state.1.size+records.length
  have positive : 1 ≤ K := by dsimp [K,commitInputSize];omega
  have linear : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have poolCount := Encoding.array_size_le_length Encoding.node state.1 (fun node _=>Encoding.node_positive_length node)
  have recordCount : records.length ≤ ((Encoding.list Sort.recordCodec).encode records).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray,List.size_toArray] using
      Encoding.array_size_le_length Sort.recordCodec records.toArray (fun record _=>record_positive_length record)
  have countVisited : visited.length ≤ records.length := by rw [←partition,List.length_append];omega
  have widthBound : width ≤ K := by dsimp [width,K,commitInputSize];omega
  obtain ⟨count,payload,mapping⟩ := commitFold_bounds state visited width (by dsimp [width];omega)
  have encodedVisited : (Encoding.sequence Sort.recordCodec visited).length ≤
      ((Encoding.list Sort.recordCodec).encode records).length := by
    rw [←partition]
    simp only [Encoding.list,List.length_append,Encoding.sequence_length,List.map_append,List.sum_append]
    omega
  have oldPayload : (Encoding.sequence Encoding.node state.1.toList).length ≤
      ((Encoding.array Encoding.node).encode state.1).length := by
    simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append]
    omega
  have nextSize : (visited.foldl commitRecord state).1.size ≤ width := by dsimp [width];omega
  have nextBits : (visited.foldl commitRecord state).1.size.size ≤ K :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (nextSize.trans widthBound)
  have payloadBound : (Encoding.sequence Encoding.node (visited.foldl commitRecord state).1.toList).length ≤ K := by
    dsimp [K,commitInputSize]
    omega
  have mapInitial : ((Encoding.array Encoding.natural).encode state.2).length ≤ K := by
    dsimp [K,commitInputSize];omega
  have multiply := Nat.mul_le_mul (countVisited.trans (recordCount.trans (show
      ((Encoding.list Sort.recordCodec).encode records).length ≤ K by dsimp [K,commitInputSize];omega)))
    (show 2*width+1 ≤ 3*K by omega)
  dsimp only
  constructor
  · simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append,Array.length_toList,Encoding.natural_length]
    change _ ≤ 10*K^2
    omega
  · change _ ≤ 10*K^2
    nlinarith only [mapping,mapInitial,multiply,linear]
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
open Executable
theorem commitStepBudget_cap (state : CanonicalState) (record : Sort.Record) (sourceLength cap : Nat)
    (positive : 1 ≤ cap) (inside : record.1 < state.2.size)
    (mappingBound : ((Encoding.array Encoding.natural).encode state.2).length ≤ cap)
    (poolBound : ((Encoding.array Encoding.node).encode state.1).length ≤ cap)
    (recordBound : (Sort.recordCodec.encode record).length ≤ cap)
    (nextPoolBound : ((Encoding.array Encoding.node).encode (commitRecord state record).1).length ≤ cap)
    (sourceBound : sourceLength ≤ cap) :
    commitStepBudget state record sourceLength ≤ 1000000*cap^4 := by
  let P := ((Encoding.array Encoding.node).encode state.1).length
  let M := ((Encoding.array Encoding.natural).encode state.2).length
  let Q := (Encoding.node.encode record.2).length
  let R := ((Encoding.array Encoding.node).encode (intern state.1 record.2).1).length
  let I := (intern state.1 record.2).2.size
  have queryBound : Q ≤ cap := by
    simp only [Sort.recordCodec,Encoding.product,List.length_append] at recordBound
    dsimp [Q];omega
  have count := Encoding.array_size_le_length Encoding.natural state.2
    (by intro n _;rw [Encoding.natural_length];omega)
  have slot : record.1+1 ≤ cap := by omega
  have resultIndex := intern_index_lt state.1 record.2
  have resultCount := Encoding.array_size_le_length Encoding.node (intern state.1 record.2).1
    (fun node _=>Encoding.node_positive_length node)
  have indexBound : I ≤ cap := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by
    change R ≤ cap at nextPoolBound
    dsimp only [R] at nextPoolBound
    omega)
  have p1 := Nat.pow_le_pow_left (show sourceLength+1 ≤ 2*cap by omega) 3
  have p2 := Nat.pow_le_pow_left (show (Sort.recordCodec.encode record).length+M+1 ≤ 3*cap by dsimp [M];omega) 3
  have p3 := Nat.pow_le_pow_left (show P+Q+1 ≤ 3*cap by dsimp [P];omega) 4
  have cube : cap^3 ≤ cap^4 := Nat.pow_le_pow_right positive (by decide)
  have linear : cap ≤ cap^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ cap^4 := one_le_pow₀ positive
  change P ≤ cap at poolBound
  change M ≤ cap at mappingBound
  change R ≤ cap at nextPoolBound
  change 2100*(sourceLength+1)^3+100*((Sort.recordCodec.encode record).length+M+1)^3+
    (8000*(P+Q+1)^4+17*M+7*Q+7*P+6*R+3*(record.1+1)+17*I+100)+2 ≤ _
  nlinarith only [p1,p2,p3,cube,linear,one,mappingBound,poolBound,queryBound,nextPoolBound,slot,indexBound]
end Counting.StackMachine.DagUpdate.Canonical
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Canonical
open Executable Routine
set_option maxHeartbeats 1600000
theorem commitFold_mapping_size (state : CanonicalState) (records : List Sort.Record) :
    (records.foldl commitRecord state).2.size=state.2.size := by
  induction records generalizing state with
  | nil => rfl
  | cons record records ih =>
    simpa only [List.foldl_cons,commitRecord_mapping_size] using ih (commitRecord state record)
def commitStepCoefficient : Nat := 1000000*10^4
theorem commitStepBudget_prefix (state : CanonicalState) (records visited rest : List Sort.Record)
    (record : Sort.Record) (suffix : List Bool) (partition : visited++record::rest=records)
    (inside : record.1 < state.2.size) :
    commitStepBudget (visited.foldl commitRecord state) record
      (Encoding.sequence Sort.recordCodec (record::rest)++suffix).length ≤
      commitStepCoefficient*(commitInputSize state records suffix)^8 := by
  let K := commitInputSize state records suffix
  let before := visited.foldl commitRecord state
  let cap := 10*K^2
  have positive : 1 ≤ K := by dsimp [K,commitInputSize];omega
  have linear : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have old := commitPrefix_encoded_bounds state records visited (record::rest) suffix partition
  have next := commitPrefix_encoded_bounds state records (visited++[record]) rest suffix
    (by simpa only [List.append_assoc,List.singleton_append] using partition)
  have nextState : (visited++[record]).foldl commitRecord state=commitRecord before record := by
    simp [before]
  dsimp only at old next
  rw [nextState] at next
  have member : record∈records := by rw [←partition];simp
  have recordBound : (Sort.recordCodec.encode record).length ≤ K := by
    have bound := Encoding.array_member_length_le Sort.recordCodec records.toArray record (by simpa using member)
    simp only [Encoding.array,Encoding.transport] at bound
    dsimp [K,commitInputSize]
    omega
  have sourceBound : (Encoding.sequence Sort.recordCodec (record::rest)++suffix).length ≤ K := by
    dsimp [K,commitInputSize]
    rw [←partition]
    simp only [Encoding.list,List.length_append,Encoding.sequence_length,List.map_append,List.sum_append]
    omega
  have sameSize : before.2.size=state.2.size := by
    exact commitFold_mapping_size state visited
  have result := commitStepBudget_cap before record
    (Encoding.sequence Sort.recordCodec (record::rest)++suffix).length cap (by dsimp [cap];omega)
    (by rw [sameSize];exact inside) old.2 old.1 (by dsimp [cap];omega) next.1 (by dsimp [cap];omega)
  refine result.trans_eq ?_
  dsimp only [cap,commitStepCoefficient]
  ring
theorem commitLoopBudget_suffix_bound (state : CanonicalState) (records visited rest : List Sort.Record)
    (suffix : List Bool) (partition : visited++rest=records)
    (inside : ∀ record∈records,record.1 < state.2.size) :
    commitLoopBudget (visited.foldl commitRecord state) rest suffix ≤
      rest.length*(commitStepCoefficient*(commitInputSize state records suffix)^8+2)+1 := by
  induction rest generalizing visited with
  | nil => simp [commitLoopBudget]
  | cons record rest ih =>
    have member : record∈records := by rw [←partition];simp
    have first := commitStepBudget_prefix state records visited rest record suffix partition (inside record member)
    have tail := ih (visited++[record]) (by simpa only [List.append_assoc,List.singleton_append] using partition)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at tail
    simp only [commitLoopBudget,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem commitLoopBudget_polynomial (state : CanonicalState) (records : List Sort.Record) (suffix : List Bool)
    (inside : ∀ record∈records,record.1 < state.2.size) :
    commitLoopBudget state records suffix ≤ (commitStepCoefficient+3)*(commitInputSize state records suffix)^9 := by
  let K := commitInputSize state records suffix
  have result := commitLoopBudget_suffix_bound state records [] records suffix rfl inside
  simp only [List.foldl_nil] at result
  have count : records.length ≤ ((Encoding.list Sort.recordCodec).encode records).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray,List.size_toArray] using
      Encoding.array_size_le_length Sort.recordCodec records.toArray (fun record _=>record_positive_length record)
  have countBound : records.length ≤ K := by dsimp [K,commitInputSize];omega
  have positive : 1 ≤ K := by dsimp [K,commitInputSize];omega
  have multiplied := Nat.mul_le_mul_right (commitStepCoefficient*K^8+2) countBound
  have linear : K ≤ K^9 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^9 := one_le_pow₀ positive
  have power : K*K^8=K^9 := by ring
  change _ ≤ (commitStepCoefficient+3)*K^9
  change commitLoopBudget state records suffix ≤ records.length*(commitStepCoefficient*K^8+2)+1 at result
  nlinarith only [result,multiplied,linear,one,power]
def commitRecordsCoefficient : Nat := commitStepCoefficient+1824
theorem commitRecords_polynomial (store : Store 94) (state : CanonicalState)
    (records : List Sort.Record) (suffix : List Bool)
    (inside : ∀ record∈records,record.1 < state.2.size)
    (source : store 92=(Encoding.list Sort.recordCodec).encode records++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode state.2)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (status : store 81=[true]) (counterEmpty : store 93=[]) (empty : CommitScratch store) :
    ∃ time ≤ commitRecordsCoefficient*((store 64).length+(store 1).length+(store 92).length+1)^9,
      Executes commitRecords store time (commitLoopResult store state records suffix) := by
  obtain ⟨time,bound,run⟩ := commitRecords_executes store state records suffix inside source mappingAt poolAt status counterEmpty empty
  let K := commitInputSize state records suffix
  have loop := commitLoopBudget_polynomial state records suffix inside
  have sourceBound : (store 92).length+1 ≤ K := by rw [source,List.length_append];dsimp [K,commitInputSize];omega
  have positive : 1 ≤ K := by dsimp [K,commitInputSize];omega
  have power := (Nat.pow_le_pow_left sourceBound 3).trans (Nat.pow_le_pow_right positive (by decide : 3 ≤ 9))
  have one : 1 ≤ K^9 := one_le_pow₀ positive
  have input : (store 64).length+(store 1).length+(store 92).length+1=K := by
    rw [poolAt,mappingAt,source,List.length_append]
    dsimp [K,commitInputSize];omega
  refine ⟨time,?_,run⟩
  rw [input]
  change time ≤ (commitStepCoefficient+1824)*K^9
  change commitLoopBudget state records suffix ≤ (commitStepCoefficient+3)*K^9 at loop
  nlinarith only [bound,loop,power,one]
end Counting.StackMachine.DagUpdate.Canonical
end


