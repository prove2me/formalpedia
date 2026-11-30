-- Prove2me | Definitions.hex_f1.hex_41.Def_ADDN_Q01_03
-- name    : ADDN_Q01_03
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:42.488748+00:00
-- url     : https://prove2.me/theorems/f1415a25-1db5-5a0d-b32e-000cefbc2160
-- title:
--   ADDN library part Q01_03
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditPrefixHeader`, `Counting.StackAuditPrefixLabelGuards`, `Counting.StackAuditPrefixDepth`, `Counting.StackAuditPrefixSelect`, `Counting.AuditPrefixCounts`, `Counting.Simulation`, `Counting.EncodingNetwork`, `Counting.StackRepeatBit`, `Counting.StackFrameSeek`, `Counting.StackFrameMove`, `Counting.StackFrameMoveMany`, `Counting.StackFrameReplaceSpec`, `Counting.StackFrameReplace`, `Counting.StackFrameReplaceArray`, `Counting.StackAuditPrefixCountItem`, `Counting.StackAuditPrefixCountLoop`, `Counting.StackAuditPrefixCountAll`, `Counting.StackNaturalPayloadRead`, `Counting.StackAnchorNodeFields`, `Counting.StackUnaryBranch`, `Counting.StackAnchorFindItem`, `Counting.StackAnchorFindStep`, `Counting.StackAnchorFindLoop`, `Counting.StackAnchorFind`, `Counting.StackSignedComplete`, `Counting.StackAnchorDifference`, `Counting.StackAnchorCoefficientRead`, `Counting.StackAnchorCoefficientSelect`, `Counting.RealizabilityPumping`, `Counting.RealizabilitySupport`, `Counting.RealizabilitySpectrum`, `Counting.SupportBitLength`, `Counting.RealizabilityWitnessBits`, `Counting.RealizabilityRecognition`, `Counting.RealizabilityRecognitionBits`, `Counting.EncodingRecognitionBounds`, `Counting.StackFrameRead`, `Counting.StackFrameReadPreserving`, `Counting.StackFramedList`, `Counting.StackFramedWrite`, `Counting.StackNaturalCallMultiply`, `Counting.StackBinaryPredecessorPositive`, `Counting.StackBinaryPredecessor`, `Counting.StackReadBranch`, `Counting.StackLookupDrop`, `Counting.StackBooleanFold` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_Q01_02`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02

section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def headerRoles : Fin 30 ↪ Fin 36 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 36=>r.val) equal)⟩
def levelRoles : Fin 6 ↪ Fin 36 := ⟨![0,30,31,4,5,6],by decide⟩
def parentRoles : Fin 6 ↪ Fin 36 := ⟨![2,32,33,4,5,6],by decide⟩
def headerMetadata : List (Fin 36) := [0,2,19]
def parsedHeader (store : Store 34) (node : Executable.Node) : Store 34 :=
  fun r=>if r=0 then node.level.bits else if r=2 then (DagValidation.parentCode node).bits
    else if r=3 then [node.leader] else if r=19 then DagValidation.nodeSuffix node else store r
abbrev headerTests : Routine 34 := sequence (relocate RealizabilityCheck.supplyHeader headerRoles)
  (sequence (Compare.preservingEquality 30 levelRoles)
    (sequence (Compare.preservingEquality 30 parentRoles)
      (sequence (move 33 3 34 4) (clearRegisters headerMetadata))))
theorem headerTests_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) (level parent : Nat)
    (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 10000*((store 17).length+level.size+parent.size+1)^4,
      Executes headerTests store time
        (Function.update (Function.update (Function.update store 31
          (decide (nodes[index].level=level)::store 31)) 33
          (decide (DagValidation.parentCode nodes[index]=parent)::store 33)) 34
          (nodes[index].leader::store 34)) := by
  let localStore : Store 28 := store ∘ headerRoles
  have localWork (r : Fin 30) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    apply work (headerRoles r) small
    intro equal
    apply different
    exact Fin.ext (congrArg (fun i:Fin 36=>i.val) equal)
  obtain ⟨readTime,readBound,reading⟩ := RealizabilityCheck.supplyHeader_executes localStore accepted tail
    status localWork e19 nodes index suffix input counter
  let node := nodes[index]
  let parsed := parsedHeader store node
  have a : Executes (relocate RealizabilityCheck.supplyHeader headerRoles) store readTime parsed := by
    apply relocate_executes_frame RealizabilityCheck.supplyHeader headerRoles _ _ _ _ readTime rfl _ _ reading
    · intro r;fin_cases r <;> simp [parsed,parsedHeader,RealizabilityCheck.supplyHeaderStore,localStore,headerRoles,node]
    · intro r outside
      have n0 : r≠0 := by intro equal;subst r;exact outside 0 rfl
      have n2 : r≠2 := by intro equal;subst r;exact outside 2 rfl
      have n3 : r≠3 := by intro equal;subst r;exact outside 3 rfl
      have n19 : r≠19 := by intro equal;subst r;exact outside 19 rfl
      simp [parsed,parsedHeader,n0,n2,n3,n19]
  have b := Compare.preservingEquality_executes 30 levelRoles parsed
    (by simp [parsed,parsedHeader,levelRoles,work])
    (by simp [parsed,parsedHeader,levelRoles,work])
    (by simp [parsed,parsedHeader,levelRoles,work])
  have leftLevel : parsed (levelRoles 0)=node.level.bits := rfl
  have rightLevel : parsed (levelRoles 1)=level.bits := by simp [parsed,parsedHeader,levelRoles,levelAt]
  have levelOutput : parsed (levelRoles 2)=store 31 := rfl
  rw [leftLevel,rightLevel,levelOutput] at b
  simp only [Encoding.bits_injective.eq_iff] at b
  let levelTested := Function.update parsed 31 (decide (node.level=level)::store 31)
  have c := Compare.preservingEquality_executes 30 parentRoles levelTested
    (by simp [levelTested,parsed,parsedHeader,parentRoles,work])
    (by simp [levelTested,parsed,parsedHeader,parentRoles,work])
    (by simp [levelTested,parsed,parsedHeader,parentRoles,work])
  have leftParent : levelTested (parentRoles 0)=(DagValidation.parentCode node).bits := by
    simp [levelTested,parsed,parsedHeader,parentRoles]
  have rightParent : levelTested (parentRoles 1)=parent.bits := by
    simp [levelTested,parsed,parsedHeader,parentRoles,parentAt]
  have parentOutput : levelTested (parentRoles 2)=store 33 := by
    simp [levelTested,parsed,parsedHeader,parentRoles]
  rw [leftParent,rightParent,parentOutput] at c
  simp only [Encoding.bits_injective.eq_iff] at c
  let tested := Function.update levelTested 33 (decide (DagValidation.parentCode node=parent)::store 33)
  have d := move_executes 33 (3:Fin 36) 34 4 (by decide) (by decide) (by decide) tested
    (by simp [tested,levelTested,parsed,parsedHeader,work])
  have leaderAt : tested 3=[node.leader] := by simp [tested,levelTested,parsed,parsedHeader]
  have leaderOutput : tested 34=store 34 := by simp [tested,levelTested,parsed,parsedHeader]
  rw [leaderAt,leaderOutput] at d
  let transferred := Function.update (Function.update tested 34 (node.leader::store 34)) 3 []
  have metadataSize := DagValidation.node_metadata_size_le node
  have tailBound := DagValidation.nodeSuffix_length_le node
  have clearBound (r : Fin 36) (member : r∈headerMetadata) :
      (transferred r).length ≤ (Encoding.node.encode node).length := by
    simp only [headerMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length ≤ _;rw [Encoding.bits_length];omega
    · exact tailBound
  obtain ⟨clearTime,clearBound',e⟩ := DagValidation.clear_selected_executes headerMetadata transferred
    (Encoding.node.encode node).length clearBound
  have final : clearedStore headerMetadata transferred=
      Function.update (Function.update (Function.update store 31
        (decide (node.level=level)::store 31)) 33
        (decide (DagValidation.parentCode node=parent)::store 33)) 34 (node.leader::store 34) := by
    funext r;fin_cases r <;>
      simp [clearedStore,headerMetadata,transferred,tested,levelTested,parsed,parsedHeader,work,e19]
  rw [final] at e
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  have nodeLength := DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeBound : (Encoding.node.encode node).length ≤ (store 17).length := by
    rw [input,List.length_append];omega
  have levelBound := Compare.preservingCost_le node.level.bits level.bits
  have parentBound := Compare.preservingCost_le (DagValidation.parentCode node).bits parent.bits
  simp only [Encoding.bits_length] at levelBound parentBound
  let S := (store 17).length+level.size+parent.size+1
  have raised : ((store 17).length+1)^4 ≤ S^4 := Nat.pow_le_pow_left (by dsimp only [S];omega) 4
  have linear : S ≤ S^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change readTime ≤ 7000*((store 17).length+1)^4 at readBound
  change clearTime ≤ 3*((Encoding.node.encode node).length+2) at clearBound'
  change readTime+1+(Compare.preservingCost node.level.bits level.bits+1+
    (Compare.preservingCost (DagValidation.parentCode node).bits parent.bits+1+
      (6*([node.leader]:List Bool).length+4+1+clearTime))) ≤ 10000*S^4
  simp only [List.length_cons,List.length_nil]
  dsimp only [S] at raised linear one ⊢
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def positiveLabel (source : Fin 52) : Routine 50 := sequence (DagValidation.emptyFlag source 1)
  (sequence (negateFlag 50 1) (ofProgram (combineFlagsProgram 50 1)))
theorem positiveLabel_executes (source : Fin 52) (store : Store 50) (n : Nat)
    (sourceAt : store source=n.bits) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail) :
    ∃ time ≤ 10,Executes (positiveLabel source) store time
      (Function.update store 1 ((accepted && decide (0<n))::tail)) := by
  have a:=DagValidation.emptyFlag_executes source (1:Fin 52) store
  rw [sourceAt,status] at a
  have zero : (n.bits=[]) ↔ n=0 := by
    constructor
    · intro equal;have value:=congrArg Encoding.value equal;simpa only [Encoding.value_bits,Encoding.value] using value
    · rintro rfl;rfl
  simp only [zero] at a
  let tested:=Function.update store 1 (decide (n=0)::accepted::tail)
  have b:=negateFlag_executes 50 (1:Fin 52) tested (decide (n=0)) (accepted::tail) (by simp [tested])
  have positive : (!decide (n=0))=decide (0<n) := by simp [Nat.pos_iff_ne_zero]
  rw [positive] at b
  let negated:=Function.update store 1 (decide (0<n)::accepted::tail)
  have bResult : Function.update tested 1 (decide (0<n)::accepted::tail)=negated := by simp [tested,negated]
  rw [bResult] at b
  have c:=combineFlags_executes 50 (1:Fin 52) negated accepted (decide (0<n)) tail (by simp [negated])
  have cResult : Function.update negated 1 ((accepted && decide (0<n))::tail)=
      Function.update store 1 ((accepted && decide (0<n))::tail) := by simp [negated]
  rw [cResult] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have cost : DagValidation.emptyFlagCost n.bits ≤ 3 := by
    unfold DagValidation.emptyFlagCost;split <;> omega
  omega
def labelCompareRoles : Fin 6 ↪ Fin 52 := ⟨![37,38,1,2,3,4],by decide⟩
abbrev candidateGuard : Routine 50 := sequence (Binary.preservingComparison 46 labelCompareRoles)
  (ofProgram (combineFlagsProgram 50 1))
theorem candidateGuard_executes (store : Store 50) (leaders candidate : Nat)
    (leadersAt : store 37=leaders.bits) (candidateAt : store 38=candidate.bits)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[])
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail) :
    ∃ time ≤ 7*(leaders.size+candidate.size)+13,
      Executes candidateGuard store time
        (Function.update store 1 ((accepted && decide (leaders≤ candidate))::tail)) := by
  have a:=Binary.preservingComparison_executes 46 labelCompareRoles store e2 e3 e4
  change Executes _ store (Binary.preservingCompareCost (store 37) (store 38))
    (Function.update store 1 (Binary.compareBits true (store 37) (store 38)::store 1)) at a
  rw [leadersAt,candidateAt,status] at a
  have value : Binary.compareBits true leaders.bits candidate.bits=decide (leaders≤ candidate) := by
    apply Bool.eq_iff_iff.mpr
    simp [Binary.compareBits_le,Encoding.value_bits]
  rw [value] at a
  let checked:=Function.update store 1 (decide (leaders≤ candidate)::accepted::tail)
  have b:=combineFlags_executes 50 (1:Fin 52) checked accepted (decide (leaders≤ candidate)) tail
    (by simp [checked])
  have final : Function.update checked 1 ((accepted && decide (leaders≤ candidate))::tail)=
      Function.update store 1 ((accepted && decide (leaders≤ candidate))::tail) := by simp [checked]
  rw [final] at b
  refine ⟨_,?_,a.sequence b⟩
  have cost:=Binary.preservingCompareCost_le leaders.bits candidate.bits
  simp only [Encoding.bits_length] at cost
  omega
abbrev labelGuards : Routine 50 := sequence (positiveLabel 37)
  (sequence candidateGuard (positiveLabel 39))
theorem labelGuards_executes (store : Store 50) (leaders candidate last : Nat)
    (leadersAt : store 37=leaders.bits) (candidateAt : store 38=candidate.bits) (lastAt : store 39=last.bits)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[])
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail) :
    ∃ time ≤ 7*(leaders.size+candidate.size)+35,
      Executes labelGuards store time (Function.update store 1
        ((((accepted && decide (0<leaders)) && decide (leaders≤ candidate)) && decide (0<last))::tail)) := by
  obtain ⟨positiveTime,positiveBound,a⟩:=positiveLabel_executes 37 store leaders leadersAt accepted tail status
  let positive:=Function.update store 1 ((accepted && decide (0<leaders))::tail)
  obtain ⟨compareTime,compareBound,b⟩:=candidateGuard_executes positive leaders candidate
    (by simp [positive,leadersAt]) (by simp [positive,candidateAt])
    (by simp [positive,e2]) (by simp [positive,e3]) (by simp [positive,e4])
    (accepted && decide (0<leaders)) tail (by simp [positive])
  let compared:=Function.update store 1 (((accepted && decide (0<leaders)) && decide (leaders≤ candidate))::tail)
  have bResult : Function.update positive 1
      (((accepted && decide (0<leaders)) && decide (leaders≤ candidate))::tail)=compared := by simp [positive,compared]
  rw [bResult] at b
  obtain ⟨lastTime,lastBound,c⟩:=positiveLabel_executes 39 compared last
    (by simp [compared,lastAt]) ((accepted && decide (0<leaders)) && decide (leaders≤ candidate)) tail
    (by simp [compared])
  simp only [compared,Function.update_idem] at c
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def depthHeaderRoles : Fin 30 ↪ Fin 52 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r:Fin 52=>r.val) same)⟩
def depthCompareRoles : Fin 6 ↪ Fin 52 := ⟨![39,0,1,4,5,6],by decide⟩
def depthMetadata : List (Fin 52) := [0,2,3,18,19]
abbrev checkDepth : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 20 18 51))
  (sequence (discardBit 18)
    (sequence (relocate RealizabilityCheck.supplyHeader depthHeaderRoles)
      (sequence (Binary.preservingComparison 46 depthCompareRoles)
        (sequence (ofProgram (combineFlagsProgram 50 1)) (clearRegisters depthMetadata)))))
theorem valid_bottom_last (vista : Executable.Vista) (valid : vista.valid=true) :
    vista.bottom+1=vista.nodes.size :=
  (Executable.backwardCover_of_allReachable vista (Executable.topological_of_valid vista valid)
    (RealizabilityVerifier.bottom_inside vista valid) (Executable.allReachable_of_valid vista valid)).1
def depthParsed (store : Store 50) (node : Executable.Node) : Store 50 :=
  fun r=>if r=0 then node.level.bits else if r=2 then (DagValidation.parentCode node).bits
    else if r=3 then [node.leader] else if r=19 then DagValidation.nodeSuffix node else store r
theorem checkDepth_executes (store : Store 50) (vista : Executable.Vista) (valid : vista.valid=true)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e51 : store 51=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (last : Nat) (lastAt : store 39=last.bits) :
    ∃ time ≤ 10000*((store 17).length+last.size+1)^4,
      Executes checkDepth store time (Function.update store 1
        ((accepted && decide (last≤(vista.node vista.bottom).level))::tail)) := by
  have bottomLast:=valid_bottom_last vista valid
  have inside:=RealizabilityVerifier.bottom_inside vista valid
  let index:Fin vista.nodes.toList.length:=⟨vista.bottom,by simpa using inside⟩
  let node:=vista.node vista.bottom
  have nodeSame : vista.nodes.toList[index]=node := by
    simp [index,node,Executable.Vista.node,Array.getElem?_eq_getElem inside]
  have a:=copy_executes 49 (20:Fin 52) 18 51 (by decide) (by decide) (by decide) store e51
  rw [nodeCount,e18,List.append_nil,List.length_replicate] at a
  let copied:=Function.update store 18 (List.replicate vista.nodes.size true)
  have b:=discardBit_executes (18:Fin 52) copied
  have countTail : (copied 18).tail=List.replicate vista.bottom true := by
    simp [copied,←bottomLast,List.replicate_succ]
  rw [countTail] at b
  let indexed:=Function.update store 18 (List.replicate vista.bottom true)
  have bResult : Function.update copied 18 (List.replicate vista.bottom true)=indexed := by
    simp [copied,indexed]
  rw [bResult] at b
  let localStore:Store 28:=indexed ∘ depthHeaderRoles
  have localWork (r:Fin 30) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    have diff:depthHeaderRoles r≠1 := by
      intro equal;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) equal)
    have diff18:depthHeaderRoles r≠18 := by
      intro equal;have:=congrArg (fun q:Fin 52=>q.val) equal
      simp only [depthHeaderRoles,Function.Embedding.coeFn_mk] at this
      omega
    simpa [localStore,indexed,diff18] using work (depthHeaderRoles r) small diff
  obtain ⟨headerTime,headerBound,c⟩:=RealizabilityCheck.supplyHeader_executes localStore accepted tail
    (by simp [localStore,indexed,depthHeaderRoles,status]) localWork
    (by simp [localStore,indexed,depthHeaderRoles,e19]) vista.nodes.toList index suffix
    (by simp [localStore,indexed,depthHeaderRoles,source])
    (by simp [localStore,indexed,depthHeaderRoles,index])
  rw [nodeSame] at c
  let parsed:=depthParsed indexed node
  have header : Executes (relocate RealizabilityCheck.supplyHeader depthHeaderRoles) indexed headerTime parsed := by
    apply relocate_executes_frame RealizabilityCheck.supplyHeader depthHeaderRoles indexed parsed
      localStore _ headerTime rfl _ _ c
    · intro r;fin_cases r <;> simp [parsed,depthParsed,depthHeaderRoles,localStore,RealizabilityCheck.supplyHeaderStore]
    · intro r outside
      have n0:r≠0 := by intro equal;subst r;exact outside 0 rfl
      have n2:r≠2 := by intro equal;subst r;exact outside 2 rfl
      have n3:r≠3 := by intro equal;subst r;exact outside 3 rfl
      have n19:r≠19 := by intro equal;subst r;exact outside 19 rfl
      simp [parsed,depthParsed,n0,n2,n3,n19]
  have d:=Binary.preservingComparison_executes 46 depthCompareRoles parsed
    (by simp [depthCompareRoles,parsed,depthParsed,indexed,work])
    (by simp [depthCompareRoles,parsed,depthParsed,indexed,work])
    (by simp [depthCompareRoles,parsed,depthParsed,indexed,work])
  have first : parsed (depthCompareRoles 0)=last.bits := by
    simp [depthCompareRoles,parsed,depthParsed,indexed,lastAt]
  have second : parsed (depthCompareRoles 1)=node.level.bits := by simp [depthCompareRoles,parsed,depthParsed]
  have oldFlag : parsed (depthCompareRoles 2)=accepted::tail := by
    simp [depthCompareRoles,parsed,depthParsed,indexed,status]
  rw [first,second,oldFlag] at d
  have comparison : Binary.compareBits true last.bits node.level.bits=decide (last≤ node.level) := by
    apply Bool.eq_iff_iff.mpr;simp [Binary.compareBits_le,Encoding.value_bits]
  rw [comparison] at d
  let tested:=Function.update parsed 1 (decide (last≤ node.level)::accepted::tail)
  have e:=combineFlags_executes 50 (1:Fin 52) tested accepted (decide (last≤ node.level)) tail
    (by simp [tested])
  let checked:=Function.update parsed 1 ((accepted && decide (last≤ node.level))::tail)
  have eResult : Function.update tested 1 ((accepted && decide (last≤ node.level))::tail)=checked := by
    simp [tested,checked]
  rw [eResult] at e
  have nodeLength:=DagValidation.node_sequence_member_le vista.nodes.toList node
    (by rw [←nodeSame];exact List.getElem_mem index.isLt)
  have nodeBound : (Encoding.node.encode node).length≤(store 17).length := by
    rw [source,List.length_append];omega
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have countBound : vista.nodes.size≤(store 17).length := by
    rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixBound:=DagValidation.nodeSuffix_length_le node
  obtain ⟨cleanTime,cleanBound,f⟩:=DagValidation.clear_selected_executes depthMetadata checked
    (store 17).length (by
      intro r member
      simp only [depthMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl
      · change node.level.bits.length≤ _;rw [Encoding.bits_length];omega
      · change (DagValidation.parentCode node).bits.length≤ _;rw [Encoding.bits_length];omega
      · change (1:Nat)≤ _;omega
      · change (List.replicate vista.bottom true).length≤ _;rw [List.length_replicate];omega
      · change (DagValidation.nodeSuffix node).length≤ _;omega)
  have final : clearedStore depthMetadata checked=Function.update store 1
      ((accepted && decide (last≤ node.level))::tail) := by
    funext r;fin_cases r <;> simp [clearedStore,depthMetadata,checked,parsed,depthParsed,indexed,work,e18,e19]
  rw [final] at f
  have tableAt : (localStore 17).length=(store 17).length := by simp [localStore,indexed,depthHeaderRoles]
  rw [tableAt] at headerBound
  have compareBound:=Binary.preservingCompareCost_le last.bits node.level.bits
  simp only [Encoding.bits_length] at compareBound
  let S:=(store 17).length+last.size+1
  have raised:=headerBound.trans (Nat.mul_le_mul_left 7000 (Nat.pow_le_pow_left
    (by dsimp only [S];omega : (store 17).length+1≤ S) 4))
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change cleanTime≤5*((store 17).length+2) at cleanBound
  refine ⟨_,?_,a.sequence (b.sequence (header.sequence (d.sequence (e.sequence f))))⟩
  change 5*vista.nodes.size+2+1+(1+1+(headerTime+1+
    (Binary.preservingCompareCost last.bits node.level.bits+1+(3+1+cleanTime))))≤10000*S^4
  dsimp only [S] at raised linear one ⊢
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
inductive HeaderMode where
  | level
  | child
  | leader
  deriving DecidableEq,Repr
def headerPredicate : HeaderMode → Bool → Bool → Bool → Bool
  | .level,atLevel,_,_=>atLevel
  | .child,atLevel,parent,_=>atLevel && parent
  | .leader,atLevel,_,leader=>atLevel && leader
def headerDecisionProgram (mode : HeaderMode) : Program where
  extraRegisters:=34
  states:=8
  code control:=match control.val with
    | 0=>.pop 31 1 1 2
    | 1=>.pop 33 3 3 3
    | 2=>match mode with
      | .level=>.pop 33 4 4 4
      | .child=>.pop 33 3 3 4
      | .leader=>.pop 33 7 7 7
    | 3=>.pop 34 5 5 5
    | 4=>.pop 34 6 6 6
    | 5=>.push 35 false 8
    | 6=>.push 35 true 8
    | 7=>.pop 34 5 5 6
    | _=>.halt
def decisionStore (store : Store 34) (mode : HeaderMode) (level parent leader : Bool) : Store 34 :=
  Function.update (Function.update (Function.update (Function.update store 31 []) 33 []) 34 [])
    35 (headerPredicate mode level parent leader::store 35)
theorem headerDecision_executes (mode : HeaderMode) (store : Store 34)
    (level parent leader : Bool) (l : store 31=[level]) (p : store 33=[parent])
    (h : store 34=[leader]) :
    Executes (ofProgram (headerDecisionProgram mode)) store 4
      (decisionStore store mode level parent leader) := by
  refine ⟨⟨8,decisionStore store mode level parent leader⟩,?_,rfl,rfl⟩
  cases mode <;> cases level <;> cases parent <;> cases leader <;>
    simp [Machine.run,step,headerDecisionProgram,decisionStore,headerPredicate,l,p,h]
def nodeMatches (mode : HeaderMode) (node : Executable.Node) (level parent : Nat) : Bool :=
  headerPredicate mode (decide (node.level=level))
    (decide (DagValidation.parentCode node=parent)) node.leader
abbrev selectNode (mode : HeaderMode) : Routine 34 :=
  sequence headerTests (ofProgram (headerDecisionProgram mode))
theorem selectNode_executes (mode : HeaderMode) (store : Store 34)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[])
    (nodes : List Executable.Node) (index : Fin nodes.length) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) (level parent : Nat)
    (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 10010*((store 17).length+level.size+parent.size+1)^4,
      Executes (selectNode mode) store time
        (Function.update store 35 (nodeMatches mode nodes[index] level parent::store 35)) := by
  obtain ⟨time,bound,a⟩:=headerTests_executes store accepted tail status work e19 nodes index suffix
    input counter level parent levelAt parentAt
  let node:=nodes[index]
  let tested:=Function.update (Function.update (Function.update store 31
    (decide (node.level=level)::store 31)) 33
    (decide (DagValidation.parentCode node=parent)::store 33)) 34 (node.leader::store 34)
  have b:=headerDecision_executes mode tested (decide (node.level=level))
    (decide (DagValidation.parentCode node=parent)) node.leader
    (by simp [tested,e31]) (by simp [tested,e33]) (by simp [tested,e34])
  have final : decisionStore tested mode (decide (node.level=level))
      (decide (DagValidation.parentCode node=parent)) node.leader=
      Function.update store 35 (nodeMatches mode node level parent::store 35) := by
    funext r
    fin_cases r <;> simp [decisionStore,tested,nodeMatches,e31,e33,e34]
  rw [final] at b
  refine ⟨time+1+4,?_,a.sequence b⟩
  have positive : 1 ≤ ((store 17).length+level.size+parent.size+1)^4 :=
    Nat.one_le_pow _ _ (by omega)
  omega
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
def countRange (vista : Executable.Vista) (mode : HeaderMode) (level parent start count : Nat) : Nat :=
  ((List.range' start count).filter (fun i=>nodeMatches mode (vista.node i) level parent)).length
@[simp] theorem countRange_zero (vista : Executable.Vista) (mode : HeaderMode) (level parent start : Nat) :
    countRange vista mode level parent start 0=0 := rfl
theorem countRange_succ (vista : Executable.Vista) (mode : HeaderMode) (level parent start count : Nat) :
    countRange vista mode level parent start (count+1)=
      (if nodeMatches mode (vista.node start) level parent then 1 else 0)+
        countRange vista mode level parent (start+1) count := by
  simp only [countRange,List.range'_succ,List.filter_cons]
  cases nodeMatches mode (vista.node start) level parent <;> simp [Nat.add_comm]
theorem countRange_le (vista : Executable.Vista) (mode : HeaderMode) (level parent start count : Nat) :
    countRange vista mode level parent start count ≤ count :=
  (List.length_filter_le _ _).trans_eq List.length_range'
theorem countRange_full_level (vista : Executable.Vista) (level parent : Nat) :
    countRange vista .level level parent 0 vista.nodes.size=(Executable.levelNodes vista level).length := by
  simp only [countRange,←List.range_eq_range',Executable.levelNodes,nodeMatches,headerPredicate]
  congr 2
theorem parentCode_eq_succ (node : Executable.Node) (parent : Nat) :
    DagValidation.parentCode node=parent+1 ↔ node.parent=some parent := by
  cases current:node.parent <;> simp [DagValidation.parentCode,current]
theorem countRange_full_children (vista : Executable.Vista) (level parent : Nat) :
    countRange vista .child level (parent+1) 0 vista.nodes.size=
      (Executable.children vista parent level).length := by
  unfold countRange Executable.children Executable.levelNodes
  rw [←List.range_eq_range',List.filter_filter]
  congr 2
  funext index
  apply Bool.eq_iff_iff.mpr
  simp [nodeMatches,headerPredicate,parentCode_eq_succ,and_comm]
theorem countRange_full_leaders (vista : Executable.Vista) (level parent : Nat) :
    countRange vista .leader level parent 0 vista.nodes.size=
      ((Executable.levelNodes vista level).filter (fun i=>(vista.node i).leader)).length := by
  unfold countRange Executable.levelNodes
  rw [←List.range_eq_range',List.filter_filter]
  congr 2
  funext index
  apply Bool.eq_iff_iff.mpr
  simp [nodeMatches,headerPredicate,and_comm]
theorem countRange_leader_positive (vista : Executable.Vista) (level parent : Nat) :
    0<countRange vista .leader level parent 0 vista.nodes.size ↔
      (Executable.levelNodes vista level).any (fun i=>(vista.node i).leader)=true := by
  rw [countRange_full_leaders]
  simp [List.length_pos_iff,List.any_eq_true]
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Simulation
open Counting.Executable Lean
abbrev RoundGraph := Array (Array Nat)
def networkRound (graph : RoundGraph) (states : Array LocalState) :
    Option (Array LocalState) := do
  let mut result := #[]
  for x in List.range states.size do
    let state ← states[x]?
    let outgoing ← graph[x]?
    let mut received := []
    for y in List.range states.size do
      let sender ← states[y]?
      let row ← graph[y]?
      let count ← row[x]?
      if sender.output.isNone && count > 0 then
        received := (sender.vista, count) :: received
    let next ← advance? state received outgoing.toList.sum
    result := result.push next
  return result
def repeatRounds (graph : RoundGraph) :
    Nat → Array LocalState → Option (Array LocalState)
  | 0, states => some states
  | rounds + 1, states => do
      let next ← networkRound graph states
      repeatRounds graph rounds next
def initialNetwork (leaders : Nat) (statuses : List Bool) : Array LocalState :=
  (statuses.map (initialState leaders)).toArray
structure Input where
  leaders : Array Bool
  rounds : Array RoundGraph
deriving Repr, BEq, DecidableEq
def Input.leaderCount (input : Input) : Nat :=
  (input.leaders.filter id).size
def graphStronglyConnected (graph : RoundGraph) : Bool :=
  DirectedCounting.strongConnectivityCheck
    (fun i j : Fin graph.size => 0 < ((graph[i.val]?.getD #[])[j.val]?.getD 0))
def Input.validate (input : Input) : Except String Unit := do
  let n := input.leaders.size
  if n == 0 then throw "leaders: the population must be nonempty"
  if input.leaderCount == 0 then throw "leaders: at least one leader is required"
  for t in List.range input.rounds.size do
    let graph := input.rounds[t]!
    if graph.size != n then
      throw ("rounds[" ++ toString (t) ++ "]: expected " ++ toString (n) ++ " rows, got " ++ toString (graph.size))
    for i in List.range n do
      let row := graph[i]!
      if row.size != n then
        throw ("rounds[" ++ toString (t) ++ "][" ++ toString (i) ++ "]: expected " ++ toString (n) ++ " columns, got " ++ toString (row.size))
    if !graphStronglyConnected graph then
      throw ("rounds[" ++ toString (t) ++ "]: the directed graph is not strongly connected")
private def atField {α : Type} (field : String) (result : Except String α) :
    Except String α := result.mapError (fun error => (toString (field) ++ ": " ++ toString (error)))
def Input.fromJson (json : Json) : Except String Input := do
  let leaderJson ← json.getObjVal? "leaders"
  let leaderArray ← atField "leaders" leaderJson.getArr?
  let mut leaders := #[]
  for i in List.range leaderArray.size do
    let leader ← atField ("leaders[" ++ toString (i) ++ "]") (leaderArray[i]!.getBool?)
    leaders := leaders.push leader
  let roundsJson ← json.getObjVal? "rounds"
  let roundsArray ← atField "rounds" roundsJson.getArr?
  let mut rounds := #[]
  for t in List.range roundsArray.size do
    let rows ← atField ("rounds[" ++ toString (t) ++ "]") (roundsArray[t]!.getArr?)
    let mut graph := #[]
    for i in List.range rows.size do
      let entries ← atField ("rounds[" ++ toString (t) ++ "][" ++ toString (i) ++ "]") (rows[i]!.getArr?)
      let mut row := #[]
      for j in List.range entries.size do
        let count ← atField ("rounds[" ++ toString (t) ++ "][" ++ toString (i) ++ "][" ++ toString (j) ++ "]") (entries[j]!.getNat?)
        row := row.push count
      graph := graph.push row
    rounds := rounds.push graph
  let input : Input := ⟨leaders, rounds⟩
  input.validate
  return input
def Input.parse (text : String) : Except String Input := do
  Input.fromJson (← Json.parse text)
def statesJson (states : Array LocalState) : Json :=
  Json.arr (states.mapIdx fun i state =>
    Json.mkObj [
      ("agent", toJson i),
      ("output", toJson state.output),
      ("vista_depth", toJson (state.vista.node state.vista.bottom).level),
      ("dag_nodes", toJson state.vista.nodes.size),
      ("dag_valid", toJson state.vista.valid)])
def roundJson (round : Nat) (states : Array LocalState) : Json :=
  Json.mkObj [("round", toJson round),
    ("all_halted", toJson (states.all fun state => state.output.isSome)),
    ("agents", statesJson states)]
def simulate (input : Input) : Except String Json := do
  input.validate
  let mut states := initialNetwork input.leaderCount input.leaders.toList
  let mut trace := #[roundJson 0 states]
  for t in List.range input.rounds.size do
    let some next := networkRound input.rounds[t]! states
      | throw ("round " ++ toString (t+1) ++ ": the executable local transition rejected its input")
    states := next
    trace := trace.push (roundJson (t+1) states)
  return Json.mkObj [
    ("population", toJson input.leaders.size),
    ("leader_count", toJson input.leaderCount),
    ("rounds_executed", toJson input.rounds.size),
    ("all_halted", toJson (states.all fun state => state.output.isSome)),
    ("trace", Json.arr trace)]
end Counting.Simulation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
def array {A : Type} (codec : Codec A) : Codec (Array A) :=
  transport (list codec) Array.toList List.toArray (by intro values; simp)
theorem array_length {A : Type} (codec : Codec A) (values : Array A) :
    ((array codec).encode values).length = 2*values.size.size+1+
      (values.toList.map (fun value => (codec.encode value).length)).sum := by
  simp only [array, transport, list_length, Array.length_toList]
theorem array_length_positive {A : Type} (codec : Codec A) (values : Array A) :
    0 < ((array codec).encode values).length := by rw [array_length]; omega
theorem array_member_length_le {A : Type} (codec : Codec A) (values : Array A) (value : A)
    (present : value ∈ values.toList) :
    (codec.encode value).length ≤ ((array codec).encode values).length := by
  have bound : (codec.encode value).length ≤
      (values.toList.map (fun a => (codec.encode a).length)).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _)
      (codec.encode value).length (List.mem_map.mpr ⟨value, present, rfl⟩)
  rw [array_length]
  omega
theorem array_size_le_length {A : Type} (codec : Codec A) (values : Array A)
    (positive : ∀ value ∈ values.toList, 0 < (codec.encode value).length) :
    values.size ≤ ((array codec).encode values).length := by
  have count := List.sum_le_sum (l := values.toList) (f := fun _ => 1)
    (g := fun value => (codec.encode value).length) (fun value member => positive value member)
  simp only [List.map_const', List.sum_replicate, Array.length_toList, smul_eq_mul, Nat.mul_one] at count
  rw [array_length]
  omega
def networkInput : Codec Simulation.Input :=
  transport (product (array boolean) (array (array (array natural))))
    (fun input => (input.leaders, input.rounds))
    (fun fields => ⟨fields.1, fields.2⟩)
    (by intro input; rfl)
theorem networkInput_roundtrip (input : Simulation.Input) (suffix : List Bool) :
    networkInput.decode (networkInput.encode input ++ suffix) = some (input, suffix) :=
  networkInput.roundtrip input suffix
theorem networkInput_injective : Function.Injective networkInput.encode := networkInput.injective
theorem networkInput_length (input : Simulation.Input) :
    (networkInput.encode input).length =
      ((array boolean).encode input.leaders).length +
      ((array (array (array natural))).encode input.rounds).length := by
  simp only [networkInput, transport, product, List.length_append]
theorem network_agents_le_length (input : Simulation.Input) :
    input.leaders.size ≤ (networkInput.encode input).length := by
  have bound := array_size_le_length boolean input.leaders (by intro value _; simp [boolean])
  rw [networkInput_length]
  omega
theorem network_rounds_le_length (input : Simulation.Input) :
    input.rounds.size ≤ (networkInput.encode input).length := by
  have bound := array_size_le_length (array (array natural)) input.rounds
    (fun value _ => array_length_positive _ value)
  rw [networkInput_length]
  omega
theorem network_arc_bits_le_length (input : Simulation.Input)
    (graph : Simulation.RoundGraph) (inGraphs : graph ∈ input.rounds.toList)
    (row : Array Nat) (inRows : row ∈ graph.toList)
    (count : Nat) (inRow : count ∈ row.toList) :
    count.size ≤ (networkInput.encode input).length := by
  have arc := array_member_length_le natural row count inRow
  have rows := array_member_length_le (array natural) graph row inRows
  have graphs := array_member_length_le (array (array natural)) input.rounds graph inGraphs
  rw [natural_length] at arc
  rw [networkInput_length]
  omega
end Counting.Encoding
end
section
namespace Counting.StackMachine.Routine
set_option backward.isDefEq.respectTransparency false
variable {extra : Nat}
abbrev repeatBit (counter target : Fin (extra+2)) (bit : Bool) : Routine extra :=
  forEach counter (pushBit target bit)
theorem repeatBit_executes (counter target : Fin (extra+2)) (bit : Bool)
    (different : counter≠target) (store : Store extra) :
    Executes (repeatBit counter target bit) store (3*(store counter).length+1)
      (Function.update (Function.update store counter []) target
        (List.replicate (store counter).length bit++store target)) := by
  generalize content : store counter=bits
  induction bits generalizing store with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty counter (pushBit target bit) store content
    refine ⟨⟨1,store⟩,ran,halted,?_⟩
    have reset : Function.update store counter []=store := by rw [←content,Function.update_eq_self]
    simp [reset]
  | cons head tail ih =>
    let consumed := Function.update store counter tail
    let next := Function.update consumed target (bit::store target)
    have nextContent : next counter=tail := by simp [next,consumed,different]
    have push := pushBit_executes target bit consumed
    have pushAs : Function.update consumed target (bit::consumed target)=next := by
      simp [next,consumed,Ne.symm different]
    rw [pushAs] at push
    obtain ⟨bodyLast,bodyRan,bodyHalted,bodyStored⟩ := push
    have first := repeat_iteration counter (pushBit target bit) store head tail content 1 bodyLast bodyRan bodyHalted
    change Machine.run (step (repeatBit counter target bit).program) 3 ⟨0,store⟩=some ⟨0,bodyLast.store⟩ at first
    rw [bodyStored] at first
    obtain ⟨last,ran,halted,stored⟩ := ih next nextContent
    refine ⟨last,?_,halted,?_⟩
    · rw [List.length_cons,show 3*(tail.length+1)+1=3+(3*tail.length+1) by omega,
        Machine.run_add,first,Option.bind_some]
      exact ran
    · rw [stored]
      have commute (n : Nat) : List.replicate n bit++bit::store target=
          bit::(List.replicate n bit++store target) := by
        induction n with
        | zero => rfl
        | succ n ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons bit) ih
      funext r
      by_cases a : r=counter
      · subst r;simp [next,consumed,different]
      · by_cases b : r=target
        · subst r;simp [next,List.replicate_succ,commute]
        · simp [next,consumed,a,b]
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
open Routine
def skipMany : Nat → List Bool → List Bool
  | 0, input => input
  | count+1, input => skipMany count (skipRest input)
def scanCost : Nat → List Bool → Nat
  | 0, _ => 1
  | count+1, input => skipCost input+2+scanCost count (skipRest input)
@[simp] theorem skipMany_empty (count : Nat) : skipMany count []=[] := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih
theorem skipMany_length (count : Nat) (input : List Bool) :
    (skipMany count input).length ≤ input.length := by
  induction count generalizing input with
  | zero => exact le_rfl
  | succ count ih => exact (ih (skipRest input)).trans (skipRest_length input)
theorem skipMany_naturals (count : Nat) (values : List Nat) :
    skipMany count (Encoding.sequence Encoding.natural values)=
      Encoding.sequence Encoding.natural (values.drop count) := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih =>
      cases values with
      | nil => simp [Encoding.sequence]
      | cons value values =>
          simp only [skipMany,Encoding.sequence,Encoding.natural,skipRest_frame,List.drop_succ_cons]
          exact ih values
def selectPayload (input : List Bool) (index : Nat) : Option (List Bool) :=
  (Encoding.unframe (skipMany index input)).map (·.1)
theorem selectPayload_naturals (values : List Nat) (index : Nat) :
    selectPayload (Encoding.sequence Encoding.natural values) index =
      (values[index]?).map Nat.bits := by
  rw [selectPayload,skipMany_naturals,←List.head?_drop]
  cases values.drop index with
  | nil => rfl
  | cons value values => simp [Encoding.sequence,Encoding.natural,Encoding.unframe_frame]
theorem selectPayload_naturalList (values : List Nat) (index : Nat) :
    selectPayload ((Encoding.list Encoding.natural).encode values) (index+1)=
      (values[index]?).map Nat.bits := by
  change (Encoding.unframe (skipMany index (skipRest
    (Encoding.frame values.length.bits++Encoding.sequence Encoding.natural values)))).map (·.1)=_
  rw [skipRest_frame]
  exact selectPayload_naturals values index
theorem scanCost_le (count : Nat) (input : List Bool) :
    scanCost count input ≤ input.length+3*count+1 := by
  induction count generalizing input with
  | zero => simp [scanCost]
  | succ count ih =>
      have next := ih (skipRest input)
      have current := skipCost_amortized input
      simp only [scanCost]
      omega
variable {extra : Nat}
def scanBody (source : Fin (extra+2)) (store : Store extra) : Store extra :=
  Function.update store source (skipRest (store source))
theorem scanIteration_source (source counter : Fin (extra+2)) (distinct : source≠counter)
    (store : Store extra) : iteration counter (scanBody source) store source=skipRest (store source) := by
  simp [iteration,scanBody,consume,distinct]
theorem scanIteration_counter (source counter : Fin (extra+2)) (distinct : source≠counter)
    (store : Store extra) : iteration counter (scanBody source) store counter=(store counter).tail := by
  simp [iteration,scanBody,consume,Ne.symm distinct]
theorem scanIteration_other (source counter r : Fin (extra+2))
    (rs : r≠source) (rc : r≠counter) (store : Store extra) :
    iteration counter (scanBody source) store r=store r := by
  simp [iteration,scanBody,consume,rs,rc]
theorem scan_iteration (source counter : Fin (extra+2)) (distinct : source≠counter)
    (count : Nat) (store : Store extra) :
    (iteration counter (scanBody source))^[count] store =
      Function.update (Function.update store counter ((store counter).drop count))
        source (skipMany count (store source)) := by
  induction count generalizing store with
  | zero => simp [skipMany]
  | succ count ih =>
      rw [Function.iterate_succ_apply,ih,scanIteration_source source counter distinct,
        scanIteration_counter source counter distinct]
      funext r
      by_cases atSource : r=source
      · subst r; simp [skipMany]
      · by_cases atCounter : r=counter
        · subst r
          simp [Ne.symm distinct,List.drop_tail]
        · simp [Function.update_of_ne atSource,Function.update_of_ne atCounter,
            scanIteration_other source counter r atSource atCounter]
theorem scan_time (source counter : Fin (extra+2)) (distinct : source≠counter)
    (count : Nat) (store : Store extra) :
    loopTime counter (scanBody source) (fun state => skipCost (state source)) count store =
      scanCost count (store source) := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      rw [loopTime,ih,scanIteration_source source counter distinct]
      simp [consume,distinct,scanCost]
theorem seek_executes (extra : Nat) (source counter : Fin (extra+2)) (distinct : source≠counter)
    (store : Store extra) :
    Executes (forEach counter (ofProgram (skipProgram extra source))) store
      (scanCost (store counter).length (store source))
      (Function.update (Function.update store counter []) source
        (skipMany (store counter).length (store source))) := by
  have run := forEach_executes counter (ofProgram (skipProgram extra source)) (scanBody source)
    (fun state => skipCost (state source)) (fun state => skip_executes extra source state)
    (fun state => by simp [scanBody,Ne.symm distinct]) (store counter).length store rfl
  rw [scan_time source counter distinct,scan_iteration source counter distinct] at run
  simpa only [List.drop_length] using run
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
def frameFront : List Bool → List Bool
  | false::_ => [false]
  | true::bit::rest => true::bit::frameFront rest
  | [true] => [true]
  | [] => []
def moveCost : List Bool → Nat
  | false::_ => 2
  | true::_::rest => 4+moveCost rest
  | [true] => 3
  | [] => 1
theorem frameFront_append (input : List Bool) : frameFront input++skipRest input=input := by
  induction input using moveCost.induct with
  | case1 rest => rfl
  | case2 bit rest ih => simpa only [frameFront,skipRest,List.cons_append] using congrArg (fun xs=>true::bit::xs) ih
  | case3 => rfl
  | case4 => rfl
theorem frameFront_frame (payload suffix : List Bool) :
    frameFront (Encoding.frame payload++suffix)=Encoding.frame payload := by
  have split := frameFront_append (Encoding.frame payload++suffix)
  rw [skipRest_frame] at split
  exact List.append_cancel_right split
theorem moveCost_amortized (input : List Bool) :
    moveCost input+2*(skipRest input).length≤2*input.length+1 := by
  induction input using moveCost.induct with
  | case1 rest => simp only [moveCost,skipRest,List.length_cons]; omega
  | case2 bit rest ih => simp only [moveCost,skipRest,List.length_cons]; omega
  | case3 => simp [moveCost,skipRest]
  | case4 => simp [moveCost,skipRest]
def moveProgram (extra : Nat) (source target : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 6
  code control := match control.val with
    | 0 => .pop source 6 1 2
    | 1 => .push target false 6
    | 2 => .push target true 3
    | 3 => .pop source 6 4 5
    | 4 => .push target false 0
    | 5 => .push target true 0
    | _ => .halt
def moveConfig (extra : Nat) (source target : Fin (extra+2))
    (control : Control (moveProgram extra source target))
    (base : Fin (extra+2) → List Bool) (input output : List Bool) : Config (moveProgram extra source target) :=
  ⟨control,fun r => if r=source then input else if r=target then output else base r⟩
theorem move_pair (extra : Nat) (source target : Fin (extra+2)) (distinct : source≠target)
    (base : Fin (extra+2) → List Bool) (bit : Bool) (input output : List Bool) :
    Machine.run (step (moveProgram extra source target)) 4
      (moveConfig extra source target 0 base (true::bit::input) output)=
      some (moveConfig extra source target 0 base input (bit::true::output)) := by
  cases bit <;> simp [Machine.run,step,moveProgram,moveConfig,distinct,Ne.symm distinct]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases a : r=source
    · subst r; simp [distinct]
    · by_cases b : r=target
      · subst r; simp [Ne.symm distinct]
      · simp [a,b]
theorem move_run (extra : Nat) (source target : Fin (extra+2)) (distinct : source≠target)
    (base : Fin (extra+2) → List Bool) (input output : List Bool) :
    Machine.run (step (moveProgram extra source target)) (moveCost input)
      (moveConfig extra source target 0 base input output)=
      some (moveConfig extra source target 6 base (skipRest input) ((frameFront input).reverse++output)) := by
  induction input using moveCost.induct generalizing output with
  | case1 rest =>
      simp [moveCost,frameFront,skipRest,Machine.run,step,moveProgram,moveConfig,Ne.symm distinct]
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases a : r=source
      · subst r; simp [distinct]
      · by_cases b : r=target
        · subst r; simp [Ne.symm distinct]
        · simp [a,b]
  | case2 bit input ih =>
      rw [moveCost,Machine.run_add,move_pair extra source target distinct,Option.bind_some,ih]
      simp only [skipRest,frameFront,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
  | case3 =>
      simp [moveCost,frameFront,skipRest,Machine.run,step,moveProgram,moveConfig,distinct,Ne.symm distinct]
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases a : r=source
      · subst r; simp [distinct]
      · by_cases b : r=target
        · subst r; simp [Ne.symm distinct]
        · simp [a,b]
  | case4 => simp [moveCost,frameFront,skipRest,Machine.run,step,moveProgram,moveConfig] <;> (try first | exact ⟨rfl, rfl⟩ | rfl)
theorem move_executes (extra : Nat) (source target : Fin (extra+2)) (distinct : source≠target)
    (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (moveProgram extra source target)) store (moveCost (store source))
      (Function.update (Function.update store source (skipRest (store source))) target
        ((frameFront (store source)).reverse++store target)) := by
  have start : moveConfig extra source target 0 store (store source) (store target)=
      (⟨0,store⟩:Config (moveProgram extra source target)) := by
    apply congrArg (Config.mk _)
    funext r
    split_ifs <;> simp_all
  refine ⟨moveConfig extra source target 6 store (skipRest (store source))
    ((frameFront (store source)).reverse++store target),?_,rfl,?_⟩
  · rw [←start]
    exact move_run extra source target distinct store (store source) (store target)
  · funext r
    dsimp only [moveConfig]
    split_ifs <;> simp_all [Function.update]
    all_goals (intro eq; exact (distinct eq).elim)
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
open Routine
def frontMany : Nat → List Bool → List Bool
  | 0, _ => []
  | count+1, input => frameFront input++frontMany count (skipRest input)
def moveManyCost : Nat → List Bool → Nat
  | 0, _ => 1
  | count+1, input => moveCost input+2+moveManyCost count (skipRest input)
theorem frontMany_append (count : Nat) (input : List Bool) :
    frontMany count input++skipMany count input=input := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih => rw [frontMany,skipMany,List.append_assoc,ih,frameFront_append]
theorem frontMany_length (count : Nat) (input : List Bool) :
    (frontMany count input).length ≤ input.length := by
  have split := congrArg List.length (frontMany_append count input)
  simp only [List.length_append] at split
  omega
theorem moveManyCost_le (count : Nat) (input : List Bool) :
    moveManyCost count input≤2*input.length+3*count+1 := by
  induction count generalizing input with
  | zero => simp [moveManyCost]
  | succ count ih =>
      have next := ih (skipRest input)
      have current := moveCost_amortized input
      simp only [moveManyCost]
      omega
variable {extra : Nat}
def moveBody (source target : Fin (extra+2)) (store : Store extra) : Store extra :=
  Function.update (Function.update store source (skipRest (store source))) target
    ((frameFront (store source)).reverse++store target)
theorem moveIteration_source (source counter target : Fin (extra+2))
    (sc : source≠counter) (st : source≠target) (store : Store extra) :
    iteration counter (moveBody source target) store source=skipRest (store source) := by
  simp [iteration,moveBody,consume,sc,st]
theorem moveIteration_target (source counter target : Fin (extra+2))
    (sc : source≠counter) (tc : target≠counter) (store : Store extra) :
    iteration counter (moveBody source target) store target=(frameFront (store source)).reverse++store target := by
  simp [iteration,moveBody,consume,sc,tc]
theorem moveIteration_counter (source counter target : Fin (extra+2))
    (sc : source≠counter) (tc : target≠counter) (store : Store extra) :
    iteration counter (moveBody source target) store counter=(store counter).tail := by
  simp [iteration,moveBody,consume,Ne.symm sc,Ne.symm tc]
theorem moveIteration_other (source counter target r : Fin (extra+2))
    (rs : r≠source) (rc : r≠counter) (rt : r≠target) (store : Store extra) :
    iteration counter (moveBody source target) store r=store r := by
  simp [iteration,moveBody,consume,rs,rc,rt]
theorem move_iteration (source counter target : Fin (extra+2))
    (sc : source≠counter) (st : source≠target) (tc : target≠counter)
    (count : Nat) (store : Store extra) :
    (iteration counter (moveBody source target))^[count] store =
      Function.update (Function.update (Function.update store counter ((store counter).drop count))
        source (skipMany count (store source))) target ((frontMany count (store source)).reverse++store target) := by
  induction count generalizing store with
  | zero => simp [frontMany,skipMany]
  | succ count ih =>
      rw [Function.iterate_succ_apply,ih,moveIteration_source source counter target sc st,
        moveIteration_counter source counter target sc tc,moveIteration_target source counter target sc tc]
      funext r
      by_cases atTarget : r=target
      · subst r
        simp [frontMany,List.reverse_append,List.append_assoc]
      · by_cases atSource : r=source
        · subst r; simp [st,skipMany]
        · by_cases atCounter : r=counter
          · subst r; simp [Ne.symm sc,Ne.symm tc,List.drop_tail]
          · simp [Function.update_of_ne atTarget,Function.update_of_ne atSource,
              Function.update_of_ne atCounter,moveIteration_other source counter target r atSource atCounter atTarget]
theorem move_time (source counter target : Fin (extra+2))
    (sc : source≠counter) (st : source≠target)
    (count : Nat) (store : Store extra) :
    loopTime counter (moveBody source target) (fun state=>moveCost (state source)) count store=
      moveManyCost count (store source) := by
  induction count generalizing store with
  | zero => rfl
  | succ count ih =>
      rw [loopTime,ih,moveIteration_source source counter target sc st]
      simp [consume,sc,moveManyCost]
theorem moveMany_executes (extra : Nat) (source counter target : Fin (extra+2))
    (sc : source≠counter) (st : source≠target) (tc : target≠counter) (store : Store extra) :
    Executes (forEach counter (ofProgram (moveProgram extra source target))) store
      (moveManyCost (store counter).length (store source))
      (Function.update (Function.update (Function.update store counter [])
        source (skipMany (store counter).length (store source)))
        target ((frontMany (store counter).length (store source)).reverse++store target)) := by
  have run := forEach_executes counter (ofProgram (moveProgram extra source target)) (moveBody source target)
    (fun state=>moveCost (state source)) (fun state=>move_executes extra source target st state)
    (fun state=>by simp [moveBody,Ne.symm sc,Ne.symm tc]) (store counter).length store rfl
  rw [move_time source counter target sc st,move_iteration source counter target sc st tc] at run
  simpa only [List.drop_length] using run
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
def replaceFieldWord (input : List Bool) (index : Nat) (replacement : List Bool) : List Bool :=
  frontMany index input++replacement++skipRest (skipMany index input)
theorem replaceFieldWord_length (input : List Bool) (index : Nat) (replacement : List Bool) :
    (replaceFieldWord input index replacement).length ≤ input.length+replacement.length := by
  have partition := congrArg List.length (frontMany_append index input)
  have suffix := skipRest_length (skipMany index input)
  simp only [List.length_append] at partition
  simp only [replaceFieldWord,List.length_append]
  omega
theorem replaceFieldWord_naturals (values : List Nat) (index replacement : Nat)
    (valid : index<values.length) :
    replaceFieldWord (Encoding.sequence Encoding.natural values) index (Encoding.natural.encode replacement)=
      Encoding.sequence Encoding.natural (values.set index replacement) := by
  induction index generalizing values with
  | zero =>
      cases values with
      | nil => simp at valid
      | cons value values => simp [replaceFieldWord,frontMany,skipMany,Encoding.sequence,Encoding.natural,skipRest_frame]
  | succ index ih =>
      cases values with
      | nil => simp at valid
      | cons value values =>
          have inside : index<values.length := by simpa using valid
          have tail := ih values inside
          simp only [replaceFieldWord,frontMany,skipMany,Encoding.sequence,Encoding.natural,
            frameFront_frame,skipRest_frame,List.set_cons_succ,List.append_assoc] at tail ⊢
          rw [tail]
theorem replaceFieldWord_naturalList (values : List Nat) (index replacement : Nat)
    (valid : index<values.length) :
    replaceFieldWord ((Encoding.list Encoding.natural).encode values) (index+1)
      (Encoding.natural.encode replacement)=
      (Encoding.list Encoding.natural).encode (values.set index replacement) := by
  change frontMany (index+1) (Encoding.frame values.length.bits++Encoding.sequence Encoding.natural values)++
    Encoding.natural.encode replacement++skipRest (skipMany (index+1)
      (Encoding.frame values.length.bits++Encoding.sequence Encoding.natural values))=_
  rw [frontMany,frameFront_frame,skipRest_frame,skipMany,skipRest_frame]
  simp only [List.append_assoc]
  have replaced := replaceFieldWord_naturals values index replacement valid
  simp only [replaceFieldWord,List.append_assoc] at replaced
  rw [replaced]
  simp only [Encoding.list,List.length_set,Encoding.natural]
end Counting.StackMachine.FieldAccess
end
section
namespace Counting.StackMachine.FieldAccess
open Routine
set_option backward.isDefEq.respectTransparency false
def replaceRoutine (extra : Nat) (w : Fin 5 ↪ Fin (extra+5)) : Routine (extra+3) :=
  sequence (forEach (w 1) (ofProgram (moveProgram (extra+3) (w 0) (w 3))))
    (sequence (ofProgram (skipProgram (extra+3) (w 0)))
      (sequence (ofProgram (ListPrograms.copyProgram (extra+2) (w 2) (w 0) (w 4)))
        (ofProgram (ListPrograms.reverseProgram (extra+3) (w 3) (w 0)))))
def replaceCost (input index replacement : List Bool) : Nat :=
  moveManyCost index.length input+1+(skipCost (skipMany index.length input)+1+
    (5*replacement.length+2+1+(2*(frontMany index.length input).length+1)))
theorem replaceCost_le (input index replacement : List Bool) :
    replaceCost input index replacement ≤ 5*input.length+3*index.length+5*replacement.length+8 := by
  have moved := moveManyCost_le index.length input
  have skipped := skipCost_le (skipMany index.length input)
  have remaining := skipMany_length index.length input
  have copied := frontMany_length index.length input
  simp only [replaceCost]
  omega
theorem replace_executes (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) (prefixEmpty : store (w 3)=[]) (workEmpty : store (w 4)=[]) :
    Executes (replaceRoutine extra w) store (replaceCost (store (w 0)) (store (w 1)) (store (w 2)))
      (Function.update (Function.update store (w 1) []) (w 0)
        (replaceFieldWord (store (w 0)) (store (w 1)).length (store (w 2)))) := by
  have distinct (i j : Fin 5) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  let before := frontMany (store (w 1)).length (store (w 0))
  let after := skipMany (store (w 1)).length (store (w 0))
  let moved := Function.update (Function.update (Function.update store (w 1) []) (w 0) after)
    (w 3) before.reverse
  let removed := Function.update moved (w 0) (skipRest after)
  let inserted := Function.update removed (w 0) (store (w 2)++skipRest after)
  have moving : Executes (forEach (w 1) (ofProgram (moveProgram (extra+3) (w 0) (w 3))))
      store (moveManyCost (store (w 1)).length (store (w 0))) moved := by
    simpa +instances only [moveProgram,prefixEmpty,List.append_nil,before,after,moved] using
      moveMany_executes (extra+3) (w 0) (w 1) (w 3) (distinct 0 1 (by decide))
        (distinct 0 3 (by decide)) (distinct 3 1 (by decide)) store
  have movedSource : moved (w 0)=after := by simp [moved,w.injective.eq_iff]
  have removing : Executes (ofProgram (skipProgram (extra+3) (w 0))) moved (skipCost after) removed := by
    simpa +instances only [skipProgram,movedSource,removed] using skip_executes (extra+3) (w 0) moved
  have removedSource : removed (w 0)=skipRest after := by simp [removed]
  have removedReplacement : removed (w 2)=store (w 2) := by simp [removed,moved,w.injective.eq_iff]
  have removedWork : removed (w 4)=[] := by simp [removed,moved,w.injective.eq_iff,workEmpty]
  have inserting : Executes (ofProgram (ListPrograms.copyProgram (extra+2) (w 2) (w 0) (w 4)))
      removed (5*(store (w 2)).length+2) inserted := by
    simpa +instances only [ListPrograms.copyProgram,removedSource,removedReplacement,inserted] using
      copy_executes (extra+2) (w 2) (w 0) (w 4) (distinct 2 0 (by decide))
        (distinct 2 4 (by decide)) (distinct 0 4 (by decide)) removed removedWork
  have insertedPrefix : inserted (w 3)=before.reverse := by simp [inserted,removed,moved,w.injective.eq_iff]
  have insertedSource : inserted (w 0)=store (w 2)++skipRest after := by simp [inserted]
  have restoring := reverse_executes (extra+3) (w 3) (w 0) (distinct 3 0 (by decide)) inserted
  simp +instances only [ListPrograms.reverseProgram] at restoring
  rw [insertedPrefix,insertedSource,List.length_reverse,List.reverse_reverse] at restoring
  have final : Function.update (Function.update inserted (w 3) []) (w 0)
      (before++(store (w 2)++skipRest after)) =
      Function.update (Function.update store (w 1) []) (w 0)
        (replaceFieldWord (store (w 0)) (store (w 1)).length (store (w 2))) := by
    funext r
    by_cases a : r=w 0
    · subst r; simp [replaceFieldWord,before,after,List.append_assoc]
    · by_cases b : r=w 3
      · subst r; simp [w.injective.eq_iff,prefixEmpty]
      · simp [Function.update_of_ne a,Function.update_of_ne b,inserted,removed,moved]
  rw [final] at restoring
  exact moving.sequence (removing.sequence (inserting.sequence restoring))
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
theorem replaceFieldWord_naturalArray (values : Array Nat) (index replacement : Nat)
    (valid : index<values.size) :
    replaceFieldWord ((Encoding.array Encoding.natural).encode values) (index+1)
      (Encoding.natural.encode replacement)=
      (Encoding.array Encoding.natural).encode (values.setIfInBounds index replacement) := by
  simpa only [Encoding.array,Encoding.transport,Array.toList_setIfInBounds] using
    replaceFieldWord_naturalList values.toList index replacement (by simpa using valid)
end Counting.StackMachine.FieldAccess
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev countItem (mode : HeaderMode) : Routine 34 := sequence (selectNode mode)
  (sequence (branchRoutine 35 (pushBit 29 true) (skip 34)) (pushBit 18 true))
def itemStore (store : Store 34) (selected : Bool) : Store 34 :=
  Function.update (Function.update store 29
    (List.replicate (if selected then 1 else 0) true++store 29)) 18 (true::store 18)
theorem countItem_executes (mode : HeaderMode) (store : Store 34)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (nodes : List Executable.Node) (index : Fin nodes.length) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) (level parent : Nat)
    (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 10020*((store 17).length+level.size+parent.size+1)^4,
      Executes (countItem mode) store time
        (itemStore store (nodeMatches mode nodes[index] level parent)) := by
  obtain ⟨selectTime,selectBound,a⟩:=selectNode_executes mode store accepted tail status work
    e19 e31 e33 e34 nodes index suffix input counter level parent levelAt parentAt
  let hit:=nodeMatches mode nodes[index] level parent
  let checked:=Function.update store 35 (hit::store 35)
  have restored : Function.update checked 35 []=store := by
    simp only [checked,Function.update_idem]
    rw [←e35,Function.update_eq_self]
  have positive : 1 ≤ ((store 17).length+level.size+parent.size+1)^4 :=
    Nat.one_le_pow _ _ (by omega)
  cases result:hit with
  | false=>
    have branch:=branch_executes_false (35:Fin 36) (pushBit 29 true) (skip 34) checked store [] 0
      (by simp [checked,result,e35]) (by rw [restored];exact skip_executes store)
    have push:=pushBit_executes (18:Fin 36) true store
    have combined:=a.sequence (branch.sequence push)
    refine ⟨selectTime+4,by omega,?_⟩
    change Executes _ _ _ (itemStore store hit)
    have final : itemStore store hit=Function.update store 18 (true::store 18) := by
      simp [itemStore,result]
    rw [final]
    exact combined
  | true=>
    have pushed:=pushBit_executes (29:Fin 36) true store
    have branch:=branch_executes_true (35:Fin 36) (pushBit 29 true) (skip 34) checked
      (Function.update store 29 (true::store 29)) [] 1
      (by simp [checked,result,e35]) (by rw [restored];exact pushed)
    let counted:=Function.update store 29 (true::store 29)
    have push:=pushBit_executes (18:Fin 36) true counted
    have sameIndex : counted 18=store 18 := by simp [counted]
    rw [sameIndex] at push
    have combined:=a.sequence (branch.sequence push)
    refine ⟨selectTime+5,by omega,?_⟩
    change Executes _ _ _ (itemStore store hit)
    have final : itemStore store hit=Function.update counted 18 (true::store 18) := by
      simp [itemStore,result,counted]
    rw [final]
    exact combined
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
abbrev countLoop (mode : HeaderMode) : Routine 34 := forEach 28 (countItem mode)
def countResult (store : Store 34) (start count matched : Nat) : Store 34 :=
  Function.update (Function.update (Function.update store 18 (List.replicate (start+count) true)) 28 [])
    29 (List.replicate matched true++store 29)
def countBudget (source : List Bool) (level parent count : Nat) : Nat :=
  count*(10020*(source.length+level.size+parent.size+1)^4+2)+1
theorem countLoop_executes (mode : HeaderMode) (vista : Executable.Vista)
    (store : Store 34) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (level parent start count : Nat) (inside : start+count ≤ vista.nodes.size)
    (index : store 18=List.replicate start true) (countdown : store 28=List.replicate count true)
    (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ countBudget (store 17) level parent count,
      Executes (countLoop mode) store time
        (countResult store start count (countRange vista mode level parent start count)) := by
  induction count generalizing start store with
  | zero=>
    have empty : store 28=[] := by simpa using countdown
    obtain ⟨run,halt⟩:=repeat_empty (28:Fin 36) (countItem mode) store empty
    have final : countResult store start 0 (countRange vista mode level parent start 0)=store := by
      simp only [countRange_zero,countResult,Nat.add_zero,List.replicate_zero,List.nil_append]
      rw [←index,Function.update_eq_self,←empty,Function.update_eq_self,Function.update_eq_self]
    refine ⟨1,by simp [countBudget],⟨1,store⟩,run,halt,final.symm⟩
  | succ count ih=>
    let popped:=Function.update store 28 (List.replicate count true)
    let nodeIndex : Fin vista.nodes.toList.length:=⟨start,by simpa using (show start<vista.nodes.size by omega)⟩
    have nodeAt : vista.nodes.toList[nodeIndex]=vista.node start := by
      simp [nodeIndex,Executable.Vista.node,show start<vista.nodes.size by omega]
    have poppedWork (r : Fin 36) (small : r.val<17) (different : r≠1) : popped r=[] := by
      have not28 : r≠28 := by intro equal;subst r;norm_num at small
      simpa [popped,not28] using work r small different
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=countItem_executes mode popped accepted tail
      (by simp [popped,status]) poppedWork (by simp [popped,e19])
      (by simp [popped,e31]) (by simp [popped,e33]) (by simp [popped,e34]) (by simp [popped,e35])
      vista.nodes.toList nodeIndex suffix (by simp [popped,input])
      (by simp [popped,index,nodeIndex]) level parent (by simp [popped,levelAt]) (by simp [popped,parentAt])
    rw [nodeAt] at bodyStore
    let hit:=nodeMatches mode (vista.node start) level parent
    let next:=itemStore popped hit
    have nextWork (r : Fin 36) (small : r.val<17) (different : r≠1) : next r=[] := by
      have not18 : r≠18 := by intro equal;subst r;norm_num at small
      have not29 : r≠29 := by intro equal;subst r;norm_num at small
      simpa [next,itemStore,not18,not29] using poppedWork r small different
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih next
      (by simp [next,itemStore,popped,status]) nextWork
      (by simp [next,itemStore,popped,e19]) (by simp [next,itemStore,popped,e31])
      (by simp [next,itemStore,popped,e33]) (by simp [next,itemStore,popped,e34])
      (by simp [next,itemStore,popped,e35]) (by simp [next,itemStore,popped,input])
      (start+1) (by omega) (by simp [next,itemStore,popped,index,List.replicate_succ])
      (by simp [next,itemStore,popped]) (by simp [next,itemStore,popped,levelAt])
      (by simp [next,itemStore,popped,parentAt])
    have firstRun:=repeat_iteration (28:Fin 36) (countItem mode) store true (List.replicate count true)
      (by simp [countdown,List.replicate_succ]) bodyTime finishBody bodyRun bodyHalt
    have final : countResult next (start+1) count (countRange vista mode level parent (start+1) count)=
        countResult store start (count+1) (countRange vista mode level parent start (count+1)) := by
      rw [countRange_succ]
      funext r
      by_cases r18 : r=18
      · subst r;simp [countResult,Nat.add_left_comm,Nat.add_comm]
      · by_cases r28 : r=28
        · subst r;simp [countResult]
        · by_cases r29 : r=29
          · subst r
            change List.replicate (countRange vista mode level parent (start+1) count) true ++
              (List.replicate (if hit then 1 else 0) true++store 29)=
              List.replicate ((if hit then 1 else 0)+countRange vista mode level parent (start+1) count) true++store 29
            rw [←List.append_assoc,List.replicate_append_replicate,Nat.add_comm]
          · simp [countResult,next,itemStore,popped,r18,r28,r29]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
    · have sameSource : popped 17=store 17 := by simp [popped]
      rw [sameSource] at bodyBound
      have nextSource : next 17=store 17 := by simp [next,itemStore,popped]
      rw [nextSource] at tailBound
      dsimp only [countBudget] at tailBound ⊢
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev countAll (mode : HeaderMode) : Routine 34 :=
  sequence (ofProgram (ListPrograms.copyProgram 33 20 28 4))
    (sequence (countLoop mode) (clear 18))
theorem countAll_executes (mode : HeaderMode) (vista : Executable.Vista)
    (store : Store 34) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (level parent : Nat) (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 20000*((store 17).length+level.size+parent.size+1)^5,
      Executes (countAll mode) store time
        (Function.update store 29
          (List.replicate (countRange vista mode level parent 0 vista.nodes.size) true++store 29)) := by
  have a:=copy_executes 33 (20:Fin 36) 28 4 (by decide) (by decide) (by decide) store
    (work _ (by decide) (by decide))
  rw [nodeCount,e28,List.append_nil,List.length_replicate] at a
  let ready:=Function.update store 28 (List.replicate vista.nodes.size true)
  have readyWork (r : Fin 36) (small : r.val<17) (different : r≠1) : ready r=[] := by
    have not28 : r≠28 := by intro equal;subst r;norm_num at small
    simpa [ready,not28] using work r small different
  obtain ⟨loopTime,loopBound,b⟩:=countLoop_executes mode vista ready accepted tail
    (by simp [ready,status]) readyWork (by simp [ready,e19]) (by simp [ready,e31])
    (by simp [ready,e33]) (by simp [ready,e34]) (by simp [ready,e35]) suffix
    (by simp [ready,input]) level parent 0 vista.nodes.size (by omega)
    (by simp [ready,e18]) (by simp [ready]) (by simp [ready,levelAt]) (by simp [ready,parentAt])
  let amount:=countRange vista mode level parent 0 vista.nodes.size
  let scanned:=countResult ready 0 vista.nodes.size amount
  have c:=clear_executes (18:Fin 36) scanned
  have physicalIndex : scanned 18=List.replicate vista.nodes.size true := by simp [scanned,countResult]
  rw [physicalIndex,List.length_replicate] at c
  have final : Function.update scanned 18 []=
      Function.update store 29 (List.replicate amount true++store 29) := by
    funext r
    by_cases r18 : r=18
    · subst r;simp [e18]
    · by_cases r28 : r=28
      · subst r;simp [scanned,countResult,ready,e28]
      · by_cases r29 : r=29
        · subst r;simp [scanned,countResult,ready]
        · simp [scanned,countResult,ready,r18,r28,r29]
  rw [final] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  let S:=(store 17).length+level.size+parent.size+1
  have lengthBound:=DagValidation.node_sequence_count_le vista.nodes.toList
  have nodes : vista.nodes.size ≤ S := by
    simp only [Array.length_toList] at lengthBound
    dsimp only [S]
    rw [input,List.length_append]
    omega
  have loopLimit : loopTime ≤ S*(10020*S^4+2)+1 := by
    apply loopBound.trans
    change vista.nodes.size*(10020*((ready 17).length+level.size+parent.size+1)^4+2)+1 ≤ _
    have sourceAt : ready 17=store 17 := by simp [ready]
    rw [sourceAt]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ nodes) 1
  have expanded : S*(10020*S^4+2)+1=10020*S^5+2*S+1 := by ring
  rw [expanded] at loopLimit
  have linear : S ≤ S^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change 5*vista.nodes.size+2+1+(loopTime+1+(vista.nodes.size+1)) ≤ 20000*S^5
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def readNaturalPayload (extra : Nat) (source target temporary flag : Fin (extra+4)) : Routine (extra+2) :=
  sequence (ofProgram (flaggedProgram extra source target temporary flag))
    (ofProgram (combineFlagsProgram (extra+2) flag))
theorem readNaturalPayload_executes (extra : Nat) (source target temporary flag : Fin (extra+4))
    (st : source≠target) (sw : source≠temporary) (tw : target≠temporary)
    (fs : flag≠source) (ft : flag≠target) (fw : flag≠temporary)
    (store : Fin (extra+4) → List Bool) (n : Nat) (suffix : List Bool)
    (accepted : Bool) (tail : List Bool)
    (input : store source=Encoding.natural.encode n++suffix)
    (status : store flag=accepted::tail) (scratch : store temporary=[]) (outEmpty : store target=[]) :
    ∃ time ≤ 3*(store source).length+8,
      Executes (readNaturalPayload extra source target temporary flag) store time
        (Function.update (Function.update store source suffix) target n.bits) := by
  obtain ⟨time,bound,reading⟩:=flagged_executes extra source target temporary flag st sw tw fs ft fw store scratch
  rw [flagged_result_updates extra source target temporary flag st sw tw fs ft fw store scratch] at reading
  have parsed : Encoding.unframe (store source)=some (n.bits,suffix) := by
    rw [input];exact Encoding.unframe_frame _ _
  simp only [unframeSuffix,unframePayload,parsed,Option.map_some,Option.getD_some,
    Option.isSome_some,outEmpty,List.append_nil] at reading
  let ready:=Function.update (Function.update store source suffix) target n.bits
  let flagged:=Function.update ready flag (true::store flag)
  have combining:=combineFlags_executes (extra+2) flag flagged accepted true tail (by simp [flagged,status])
  have final : Function.update flagged flag ((accepted && true)::tail)=ready := by
    simp only [flagged,Bool.and_true,Function.update_idem]
    have same : ready flag=accepted::tail := by simp [ready,fs,ft,status]
    rw [←same,Function.update_eq_self]
  rw [final] at combining
  exact ⟨time+1+3,by omega,reading.sequence combining⟩
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.AnchorNode
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def file (input level parent leader degree flag : List Bool) : Store 7 :=
  ![input,level,parent,leader,degree,flag,[],[],[]]
def headerRoles : Fin 6 ↪ Fin 9 := ⟨![0,1,2,3,5,6],by decide⟩
abbrev fields : Routine 7 := sequence (DagValidation.headerRoutine 3 headerRoles)
  (sequence (readNaturalPayload 5 0 4 6 5) (clear 5))
theorem fields_executes (node : Executable.Node) (suffix : List Bool) :
    ∃ time  ≤  10*(Encoding.node.encode node++suffix).length+30,
      Executes fields (file (Encoding.node.encode node++suffix) [] [] [] [] []) time
        (file ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix)
          node.level.bits (DagValidation.parentCode node).bits [node.leader] node.degree.bits []) := by
  let rest := (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix
  let start := file (Encoding.node.encode node++suffix) [] [] [] [] []
  obtain ⟨headerTime,headerBound,headerRun⟩ := DagValidation.header_executes 3 headerRoles start rfl
  have header := DagValidation.header_node node suffix
  let parsed := file (Encoding.natural.encode node.degree++rest) node.level.bits
    (DagValidation.parentCode node).bits [node.leader] [] [true]
  have headerStore : DagValidation.headerStore 3 headerRoles start=parsed := by
    funext r;fin_cases r <;> simp [DagValidation.headerStore,start,file,headerRoles,header,parsed,rest,List.append_assoc]
  rw [headerStore] at headerRun
  obtain ⟨degreeTime,degreeBound,degreeRun⟩ := readNaturalPayload_executes 5 (0:Fin 9) 4 6 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    parsed node.degree rest true [] rfl rfl rfl rfl
  let extracted := file rest node.level.bits (DagValidation.parentCode node).bits [node.leader] node.degree.bits [true]
  have degreeStore : Function.update (Function.update parsed 0 rest) 4 node.degree.bits=extracted := by
    funext r;fin_cases r <;> simp [parsed,extracted,file]
  rw [degreeStore] at degreeRun
  have cleared := clear_executes (5:Fin 9) extracted
  have clearStore : Function.update extracted 5 []=
      file rest node.level.bits (DagValidation.parentCode node).bits [node.leader] node.degree.bits [] := by
    funext r;fin_cases r <;> simp [extracted,file]
  rw [clearStore] at cleared
  refine ⟨_,?_,headerRun.sequence (degreeRun.sequence cleared)⟩
  change headerTime ≤ 6*(Encoding.node.encode node++suffix).length+17 at headerBound
  change degreeTime ≤ 3*(Encoding.natural.encode node.degree++rest).length+8 at degreeBound
  have suffixBound := DagValidation.header_suffix_le (Encoding.node.encode node++suffix)
  rw [header] at suffixBound
  simp only [List.append_assoc] at suffixBound
  change (Encoding.natural.encode node.degree++rest).length ≤ (Encoding.node.encode node++suffix).length at suffixBound
  change headerTime+1+(degreeTime+1+2) ≤  _
  omega
end Counting.StackMachine.AnchorNode
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open EncodingPrograms
def branchUnary {registers : Nat} (counter : Fin (registers+2)) (nonzero zero : Routine registers) : Routine registers :=
  branchRoutine counter (sequence (pushBit counter true) nonzero) zero
theorem branchUnary_zero {registers : Nat} (counter : Fin (registers+2)) (nonzero zero : Routine registers)
    (store result : Store registers) (time : Nat) (empty : store counter=[])
    (executed : Executes zero store time result) :
    Executes (branchUnary counter nonzero zero) store (1+time) result :=
  branch_executes_empty counter _ _ store result time empty executed
theorem branchUnary_nonzero {registers : Nat} (counter : Fin (registers+2)) (nonzero zero : Routine registers)
    (store result : Store registers) (tail : List Bool) (time : Nat) (nonempty : store counter=true::tail)
    (executed : Executes nonzero store time result) :
    Executes (branchUnary counter nonzero zero) store (time+3) result := by
  have restored := pushBit_executes counter true (Function.update store counter tail)
  have equal : Function.update (Function.update store counter tail) counter
      (true::Function.update store counter tail counter) = store := by
    rw [Function.update_self,Function.update_idem,← nonempty,Function.update_eq_self]
  rw [equal] at restored
  have combined := restored.sequence executed
  have run := branch_executes_true counter (sequence (pushBit counter true) nonzero) zero store result tail
    (1+1+time) nonempty combined
  simpa only [branchUnary,show 1+(1+1+time)=time+3 by omega] using run
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.AnchorFind
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def file (input query key value result pending equality counter : List Bool) : Store 11 :=
  ![input,query,key,value,result,pending,[],equality,[],[],[],[],counter]
def pairRoles : Fin 5 ↪ Fin 13 := ⟨![0,2,3,8,6],by decide⟩
def equalityRoles : Fin 6 ↪ Fin 13 := ⟨![1,2,7,8,9,10],by decide⟩
abbrev takeValue : Routine 11 := sequence (clear 4) (sequence (move 10 3 4 11) (pushBit 5 false))
abbrev compareValue : Routine 11 := sequence (Compare.preservingEquality 7 equalityRoles)
  (branchRoutine 7 takeValue (pushBit 5 true))
abbrev dispatch : Routine 11 := branchRoutine 5 compareValue (pushBit 5 false)
abbrev cleanup : Routine 11 := sequence (clear 2) (clear 3)
abbrev item : Routine 11 := sequence (pairRoutine 8 pairRoles) (sequence (clear 6) (sequence dispatch cleanup))
theorem takeValue_executes (input query key value result counter : List Bool) :
    Executes takeValue (file input query key value result [] [] counter)
      (result.length+6*value.length+8)
      (file input query key [] value [false] [] counter) := by
  have erased := clear_executes (4:Fin 13) (file input query key value result [] [] counter)
  have eraseStore : Function.update (file input query key value result [] [] counter) 4 []=
      file input query key value [] [] [] counter := by funext r;fin_cases r <;> simp [file]
  rw [eraseStore] at erased
  have moved := move_executes 10 (3:Fin 13) 4 11 (by decide) (by decide) (by decide)
    (file input query key value [] [] [] counter) rfl
  have moveStore : Function.update (Function.update (file input query key value [] [] [] counter) 4
      (value++[])) 3 []=file input query key [] value [] [] counter := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*value.length+4)
    (Function.update (Function.update (file input query key value [] [] [] counter) 4 (value++[])) 3 []) at moved
  rw [moveStore] at moved
  have marked := pushBit_executes (5:Fin 13) false (file input query key [] value [] [] counter)
  have markStore : Function.update (file input query key [] value [] [] counter) 5 [false]=
      file input query key [] value [false] [] counter := by funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file input query key [] value [] [] counter) 5 [false]) at marked
  rw [markStore] at marked
  have combined := erased.sequence (moved.sequence marked)
  convert combined using 1
  simp [file]
  omega
theorem dispatch_executes (input query key value result counter : List Bool) (pending : Bool) :
    ∃ time ≤ 30*(query.length+key.length+value.length+result.length+1),
      Executes dispatch (file input query key value result [pending] [] counter) time
        (file input query key (if pending && decide (query=key) then [] else value)
          (if pending && decide (query=key) then value else result)
          [pending && !decide (query=key)] [] counter) := by
  cases pending with
  | false =>
    have pushed := pushBit_executes (5:Fin 13) false (file input query key value result [] [] counter)
    have same : Function.update (file input query key value result [] [] counter) 5 [false]=
        file input query key value result [false] [] counter := by funext r;fin_cases r <;> simp [file]
    change Executes _ _ 1 (Function.update (file input query key value result [] [] counter) 5 [false]) at pushed
    rw [same] at pushed
    have erased : Function.update (file input query key value result [false] [] counter) 5 []=
        file input query key value result [] [] counter := by funext r;fin_cases r <;> simp [file]
    have ran := branch_executes_false (5:Fin 13) compareValue (pushBit 5 false)
      (file input query key value result [false] [] counter)
      (file input query key value result [false] [] counter) [] 1 rfl (erased.symm ▸ pushed)
    exact ⟨2,by omega,by simpa [dispatch] using ran⟩
  | true =>
    have compared := Compare.preservingEquality_executes 7 equalityRoles
      (file input query key value result [] [] counter) rfl rfl rfl
    have comparedStore : Function.update (file input query key value result [] [] counter) 7 [decide (query=key)]=
        file input query key value result [] [decide (query=key)] counter := by
      funext r;fin_cases r <;> simp [file]
    change Executes _ _ (Compare.preservingCost query key)
      (Function.update (file input query key value result [] [] counter) 7 [decide (query=key)]) at compared
    rw [comparedStore] at compared
    have erasedEquality (bit : Bool) : Function.update (file input query key value result [] [bit] counter) 7 []=
        file input query key value result [] [] counter := by funext r;fin_cases r <;> simp [file]
    have erasedPending : Function.update (file input query key value result [true] [] counter) 5 []=
        file input query key value result [] [] counter := by funext r;fin_cases r <;> simp [file]
    have cost := Compare.preservingCost_le query key
    by_cases same : query=key
    · have truth : decide (query=key)=true := by simp [same]
      rw [truth] at compared
      have taken := takeValue_executes input query key value result counter
      have branched := branch_executes_true (7:Fin 13) takeValue (pushBit 5 true)
        (file input query key value result [] [true] counter)
        (file input query key [] value [false] [] counter) [] _ rfl
        ((erasedEquality true).symm ▸ taken)
      have combined := compared.sequence branched
      have ran := branch_executes_true (5:Fin 13) compareValue (pushBit 5 false)
        (file input query key value result [true] [] counter)
        (file input query key [] value [false] [] counter) [] _ rfl
        (erasedPending.symm ▸ combined)
      refine ⟨1+(Compare.preservingCost query key+1+(1+(result.length+6*value.length+8))),?_,?_⟩
      · omega
      · simpa [dispatch,same] using ran
    · have falsity : decide (query=key)=false := by simp [same]
      rw [falsity] at compared
      have pushed := pushBit_executes (5:Fin 13) true (file input query key value result [] [] counter)
      have pushStore : Function.update (file input query key value result [] [] counter) 5 [true]=
          file input query key value result [true] [] counter := by funext r;fin_cases r <;> simp [file]
      change Executes _ _ 1 (Function.update (file input query key value result [] [] counter) 5 [true]) at pushed
      rw [pushStore] at pushed
      have branched := branch_executes_false (7:Fin 13) takeValue (pushBit 5 true)
        (file input query key value result [] [false] counter)
        (file input query key value result [true] [] counter) [] 1 rfl
        ((erasedEquality false).symm ▸ pushed)
      have combined := compared.sequence branched
      have ran := branch_executes_true (5:Fin 13) compareValue (pushBit 5 false)
        (file input query key value result [true] [] counter)
        (file input query key value result [true] [] counter) [] _ rfl
        (erasedPending.symm ▸ combined)
      exact ⟨1+(Compare.preservingCost query key+1+(1+1)),by omega,
        by simpa [dispatch,same] using ran⟩
end Counting.StackMachine.AnchorFind
end
section
namespace Counting.StackMachine.AnchorFind
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem cleanup_executes (input query key value result pending counter : List Bool) :
    Executes cleanup (file input query key value result pending [] counter)
      (key.length+value.length+3) (file input query [] [] result pending [] counter) := by
  have first := clear_executes (2:Fin 13) (file input query key value result pending [] counter)
  have firstStore : Function.update (file input query key value result pending [] counter) 2 []=
      file input query [] value result pending [] counter := by funext r;fin_cases r <;> simp [file]
  rw [firstStore] at first
  have second := clear_executes (3:Fin 13) (file input query [] value result pending [] counter)
  have secondStore : Function.update (file input query [] value result pending [] counter) 3 []=
      file input query [] [] result pending [] counter := by funext r;fin_cases r <;> simp [file]
  rw [secondStore] at second
  have composed := first.sequence second
  convert composed using 1
  simp [file]
  omega
theorem item_executes (query result counter : List Bool) (pending : Bool)
    (edge : Nat×Nat) (suffix : List Bool) :
    ∃ time ≤ 100*(((Encoding.product Encoding.natural Encoding.natural).encode edge).length+
        suffix.length+query.length+result.length+1),
      Executes item
        (file ((Encoding.product Encoding.natural Encoding.natural).encode edge++suffix)
          query [] [] result [pending] [] counter) time
        (file suffix query [] [] (if pending && decide (query=edge.1.bits) then edge.2.bits else result)
          [pending && !decide (query=edge.1.bits)] [] counter) := by
  let input := (Encoding.product Encoding.natural Encoding.natural).encode edge++suffix
  let start := file input query [] [] result [pending] [] counter
  obtain ⟨readTime,readBound,readRun⟩ := pair_executes 8 pairRoles pairRoles.injective start rfl
  rw [pair_result_spec 8 pairRoles pairRoles.injective] at readRun
  have parsed : parsePair input=⟨edge.1.bits,edge.2.bits,suffix,true⟩ := parsePair_frames _ _ _
  let next := file suffix query edge.1.bits edge.2.bits result [pending] [] counter
  have readStore : pairExpected 8 pairRoles start=Function.update next 6 [true] := by
    funext r;fin_cases r <;> simp [pairExpected,start,next,file,pairRoles,parsed]
  rw [readStore] at readRun
  have cleared := clear_executes (6:Fin 13) (Function.update next 6 [true])
  have restored : Function.update (Function.update next 6 [true]) 6 []=next := by
    funext r;fin_cases r <;> simp [next,file]
  rw [restored] at cleared
  obtain ⟨dispatchTime,dispatchBound,dispatched⟩ := dispatch_executes suffix query edge.1.bits edge.2.bits result counter pending
  have cleaned := cleanup_executes suffix query edge.1.bits
    (if pending && decide (query=edge.1.bits) then [] else edge.2.bits)
    (if pending && decide (query=edge.1.bits) then edge.2.bits else result)
    [pending && !decide (query=edge.1.bits)] counter
  have composed := readRun.sequence (cleared.sequence (dispatched.sequence cleaned))
  refine ⟨_,?_,composed⟩
  change readTime≤ 6*input.length+13 at readBound
  have inputLength : input.length=2*edge.1.bits.length+1+(2*edge.2.bits.length+1)+suffix.length := by
    simp [input,Encoding.product,Encoding.natural,Encoding.frame_length,Nat.add_assoc]
  have valueLength : (if pending && decide (query=edge.1.bits) then [] else edge.2.bits).length≤ edge.2.bits.length := by
    split <;> simp
  change readTime+1+(2+1+(dispatchTime+1+
    (edge.1.bits.length+(if pending && decide (query=edge.1.bits) then [] else edge.2.bits).length+3)))≤ _
  have wholeLength : ((Encoding.product Encoding.natural Encoding.natural).encode edge).length+suffix.length=input.length := List.length_append.symm
  rw [wholeLength]
  omega
end Counting.StackMachine.AnchorFind
end
section
namespace Counting.StackMachine.AnchorFind
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev edgeCodec := Encoding.product Encoding.natural Encoding.natural
def search (query : List Bool) : List (Nat×Nat) → Bool → List Bool → Bool×List Bool
  | [],pending,result => (pending,result)
  | edge::edges,pending,result => search query edges
      (pending && !decide (query=edge.1.bits))
      (if pending && decide (query=edge.1.bits) then edge.2.bits else result)
theorem search_false (query : List Bool) (edges : List (Nat×Nat)) (result : List Bool) :
    search query edges false result=(false,result) := by
  induction edges with
  | nil => rfl
  | cons edge edges ih => simpa [search] using ih
theorem search_find (query : Nat) (edges : List (Nat×Nat)) (result : List Bool) :
    (search query.bits edges true result).2=
      ((edges.find? (fun edge=>edge.1==query)).map (fun edge=>edge.2.bits)).getD result := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    by_cases equal : query=edge.1
    · simp [search,equal,search_false]
    · have ne : edge.1≠query := Ne.symm equal
      simpa [search,Encoding.bits_injective.eq_iff,equal,ne] using ih
abbrev loop : Routine 11 := forEach 12 item
theorem loop_executes (query : List Bool) (edges : List (Nat×Nat)) (suffix : List Bool)
    (pending : Bool) (result counter : List Bool) (length : counter.length=edges.length)
    (limit : Nat) (inputBound : (Encoding.sequence edgeCodec edges++suffix).length ≤  limit)
    (resultBound : result.length ≤  limit) :
    ∃ time  ≤  edges.length*(100*(2*limit+query.length+1)+2)+1,
      Executes loop (file (Encoding.sequence edgeCodec edges++suffix) query [] [] result [pending] [] counter)
        time (file suffix query [] [] (search query edges pending result).2
          [(search query edges pending result).1] [] []) := by
  induction edges generalizing pending result counter with
  | nil =>
    have nil : counter=[] := List.length_eq_zero_iff.mp length
    subst counter
    obtain ⟨ran,halted⟩ := repeat_empty (12:Fin 13) item
      (file suffix query [] [] result [pending] [] []) rfl
    exact ⟨1,by simp,⟨1,file suffix query [] [] result [pending] [] []⟩,ran,halted,rfl⟩
  | cons edge edges ih =>
    cases counter with
    | nil => simp at length
    | cons bit counter =>
      let source := Encoding.sequence edgeCodec edges++suffix
      let start := file (edgeCodec.encode edge++source) query [] [] result [pending] [] (bit::counter)
      let selected := pending && decide (query=edge.1.bits)
      let nextPending := pending && !decide (query=edge.1.bits)
      let nextResult := if selected then edge.2.bits else result
      have popped : Function.update start 12 counter=
          file (edgeCodec.encode edge++source) query [] [] result [pending] [] counter := by
        funext r;fin_cases r <;> simp [start,file]
      obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalted,bodyStore⟩ :=
        item_executes query result counter pending edge source
      have nextLength : counter.length=edges.length := by simpa using length
      have nextInput : (Encoding.sequence edgeCodec edges++suffix).length ≤  limit := by
        simp only [Encoding.sequence,List.length_append] at inputBound ⊢
        omega
      have countLength : edge.2.bits.length ≤  limit := by
        have encoded : (edgeCodec.encode edge).length=2*edge.1.bits.length+1+(2*edge.2.bits.length+1) := by
          simp [edgeCodec,Encoding.product,Encoding.natural,Encoding.frame_length]
        simp only [Encoding.sequence,List.length_append] at inputBound
        omega
      have nextBound : nextResult.length ≤  limit := by dsimp only [nextResult];split <;> assumption
      obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalted,tailStore⟩ :=
        ih nextPending nextResult counter nextLength nextInput nextBound
      have firstRun := repeat_iteration (12:Fin 13) item start bit counter rfl bodyTime bodyFinish
        (popped.symm ▸ bodyRun) bodyHalted
      refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalted,?_⟩
      · have bodyLimit : bodyTime ≤ 100*(2*limit+query.length+1) := by
          change bodyTime ≤ 100*((edgeCodec.encode edge).length+source.length+query.length+result.length+1) at bodyBound
          have allInput : (edgeCodec.encode edge).length+source.length ≤ limit := by
            simpa only [Encoding.sequence,List.length_append,List.append_assoc,source] using inputBound
          omega
        simp only [List.length_cons]
        nlinarith
      · simp only [Encoding.sequence,List.append_assoc]
        change Machine.run (step (forEach 12 item).program) (bodyTime+2+tailTime) ⟨0,start⟩=some tailFinish
        rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
      · simpa only [search,nextPending,nextResult,selected] using tailStore
end Counting.StackMachine.AnchorFind
end
section
namespace Counting.StackMachine.AnchorFind
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def bank (input query result pending counter flag : List Bool) : Store 19 :=
  fun r=>if r=0 then input else if r=17 then query else if r=18 then result
    else if r=19 then pending else if r=20 then counter else if r=1 then flag else []
def headerRoles : Fin 17 ↪ Fin 21 := ⟨![0,1,2,3,20,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def loopRoles : Fin 13 ↪ Fin 21 := ⟨![0,17,2,3,18,19,6,7,8,9,10,11,20],by decide⟩
abbrev initializeFlags : Routine 19 := sequence (pushBit 1 true) (pushBit 19 true)
abbrev readHeader : Routine 19 := readListHeader 4 headerRoles
abbrev lookup : Routine 19 := sequence initializeFlags
  (sequence readHeader (sequence (relocate loop loopRoles) (sequence (clear 19) (clear 1))))
theorem initializeFlags_executes (input query : List Bool) :
    Executes initializeFlags (bank input query [] [] [] []) 3 (bank input query [] [true] [] [true]) := by
  have first := pushBit_executes (1:Fin 21) true (bank input query [] [] [] [])
  have firstStore : Function.update (bank input query [] [] [] []) 1 [true]=bank input query [] [] [] [true] := by
    funext r;fin_cases r <;> simp [bank]
  change Executes _ _ 1 (Function.update (bank input query [] [] [] []) 1 [true]) at first
  rw [firstStore] at first
  have second := pushBit_executes (19:Fin 21) true (bank input query [] [] [] [true])
  have secondStore : Function.update (bank input query [] [] [] [true]) 19 [true]=bank input query [] [true] [] [true] := by
    funext r;fin_cases r <;> simp [bank]
  change Executes _ _ 1 (Function.update (bank input query [] [] [] [true]) 19 [true]) at second
  rw [secondStore] at second
  exact first.sequence second
theorem readHeader_executes (edges : List (Nat×Nat)) (suffix query : List Bool) :
    ∃ time  ≤ 1820*(((Encoding.list edgeCodec).encode edges++suffix).length+1)^3,
      Executes readHeader (bank ((Encoding.list edgeCodec).encode edges++suffix) query [] [true] [] [true]) time
        (bank (Encoding.sequence edgeCodec edges++suffix) query [] [true] (List.replicate edges.length true) [true]) := by
  obtain ⟨time,bounded,ran⟩ := readListHeader_canonical 4 headerRoles
    (bank ((Encoding.list edgeCodec).encode edges++suffix) query [] [true] [] [true]) true [] rfl
    (by intro i member;fin_cases i <;> simp_all [headerRoles,bank]) edgeCodec
    (by intro edge;simp [edgeCodec,Encoding.product,Encoding.natural,Encoding.frame_length])
    edges suffix rfl
  have same : Function.update (Function.update
      (bank ((Encoding.list edgeCodec).encode edges++suffix) query [] [true] [] [true]) 0
      (Encoding.sequence edgeCodec edges++suffix)) 20 (List.replicate edges.length true)=
      bank (Encoding.sequence edgeCodec edges++suffix) query [] [true] (List.replicate edges.length true) [true] := by
    funext r;fin_cases r <;> simp [bank]
  change Executes _ _ _ (Function.update (Function.update
      (bank ((Encoding.list edgeCodec).encode edges++suffix) query [] [true] [] [true]) 0
      (Encoding.sequence edgeCodec edges++suffix)) 20 (List.replicate edges.length true)) at ran
  rw [same] at ran
  exact ⟨time,bounded,ran⟩
private theorem edge_count_le (edges : List (Nat×Nat)) :
    edges.length ≤ (Encoding.sequence edgeCodec edges).length := by
  induction edges with
  | nil => rfl
  | cons edge edges ih =>
    have positive : 0<(edgeCodec.encode edge).length := by
      simp [edgeCodec,Encoding.product,Encoding.natural,Encoding.frame_length]
    simp only [Encoding.sequence,List.length_append,List.length_cons]
    omega
theorem lookup_executes (edges : List (Nat×Nat)) (query : Nat) (suffix : List Bool) :
    ∃ time  ≤  5000*(((Encoding.list edgeCodec).encode edges++suffix).length+query.size+1)^3,
      Executes lookup (bank ((Encoding.list edgeCodec).encode edges++suffix) query.bits [] [] [] []) time
        (bank suffix query.bits
          (((edges.find? (fun edge=>edge.1==query)).map Prod.snd).getD 0).bits [] [] []) := by
  let input := (Encoding.list edgeCodec).encode edges++suffix
  let source := Encoding.sequence edgeCodec edges++suffix
  have inputLength : input.length=2*edges.length.size+1+source.length := by
    simp [input,source,Encoding.list,Encoding.natural,Encoding.frame_length,Encoding.bits_length,Nat.add_assoc]
  have before := initializeFlags_executes input query.bits
  obtain ⟨headerTime,headerBound,headerRun⟩ := readHeader_executes edges suffix query.bits
  obtain ⟨loopTime,loopBound,loopRun⟩ := loop_executes query.bits edges suffix true []
    (List.replicate edges.length true) (by simp) input.length (by change source.length ≤ input.length;omega) (by simp)
  let finish := search query.bits edges true []
  have lifted : Executes (relocate loop loopRoles)
      (bank source query.bits [] [true] (List.replicate edges.length true) [true]) loopTime
      (bank suffix query.bits finish.2 [finish.1] [] [true]) := by
    apply relocate_executes_frame loop loopRoles _ _ _ _ loopTime _ _ _ loopRun
    · funext r;fin_cases r <;> simp [bank,file,loopRoles,source]
    · intro r;fin_cases r <;> simp [bank,file,loopRoles,finish]
    · intro r outside
      have n0 : r≠0 := by intro eq;subst r;exact outside 0 rfl
      have n18 : r≠18 := by intro eq;subst r;exact outside 4 rfl
      have n19 : r≠19 := by intro eq;subst r;exact outside 5 rfl
      have n20 : r≠20 := by intro eq;subst r;exact outside 12 rfl
      simp [bank,n0,n18,n19,n20]
  have erasePending := clear_executes (19:Fin 21) (bank suffix query.bits finish.2 [finish.1] [] [true])
  have pendingStore : Function.update (bank suffix query.bits finish.2 [finish.1] [] [true]) 19 []=
      bank suffix query.bits finish.2 [] [] [true] := by funext r;fin_cases r <;> simp [bank]
  rw [pendingStore] at erasePending
  have eraseFlag := clear_executes (1:Fin 21) (bank suffix query.bits finish.2 [] [] [true])
  have flagStore : Function.update (bank suffix query.bits finish.2 [] [] [true]) 1 []=
      bank suffix query.bits finish.2 [] [] [] := by funext r;fin_cases r <;> simp [bank]
  rw [flagStore] at eraseFlag
  have result : finish.2=(((edges.find? (fun edge=>edge.1==query)).map Prod.snd).getD 0).bits := by
    dsimp only [finish]
    rw [search_find]
    cases found : edges.find? (fun edge=>edge.1==query) <;> simp
  have composed := before.sequence (headerRun.sequence (lifted.sequence (erasePending.sequence eraseFlag)))
  rw [result] at composed
  refine ⟨_,?_,composed⟩
  change 3+1+(headerTime+1+(loopTime+1+(2+1+2))) ≤  _
  change headerTime ≤ 1820*(input.length+1)^3 at headerBound
  have count := edge_count_le edges
  have countBound : edges.length ≤ input.length := by
    have sourceLength : source.length=(Encoding.sequence edgeCodec edges).length+suffix.length := List.length_append
    omega
  rw [Encoding.bits_length] at loopBound
  have headerRaised : headerTime ≤ 1820*(input.length+query.size+1)^3 := headerBound.trans (by gcongr;omega)
  have linear : input.length+query.size+1 ≤ (input.length+query.size+1)^3 := Nat.le_self_pow (by decide) _
  have square : (input.length+query.size+1)^2 ≤ (input.length+query.size+1)^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have loopRaised : loopTime ≤  202*(input.length+query.size+1)^2+1 := by nlinarith
  nlinarith
theorem lookup_countFrom (node : Executable.Node) (query : Nat) (suffix : List Bool) :
    ∃ time  ≤  5000*(((Encoding.list edgeCodec).encode node.incoming++suffix).length+query.size+1)^3,
      Executes lookup (bank ((Encoding.list edgeCodec).encode node.incoming++suffix) query.bits [] [] [] []) time
        (bank suffix query.bits (Executable.countFrom node query).bits [] [] []) :=
  lookup_executes node.incoming query suffix
end Counting.StackMachine.AnchorFind
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Signed
open Routine
abbrev signedAdditionRoutine : Routine 10 := sequence parsedAddition formatOutput
theorem signedAddition_computes :
    ComputesIn signedAdditionRoutine.program signedAdditionFunction (Complexity.polynomial 100 1) := by
  intro input
  obtain ⟨parseTime,parseBound,parsed⟩ := parsed_addition_executes input
  obtain ⟨formatTime,formatBound,formatted⟩ := formatOutput_executes
    (parsedSuffix input) (sumPayload input).2 (sumPayload input).1
  obtain ⟨finish,ran,halted,stored⟩ := parsed.sequence formatted
  refine ⟨parseTime+1+formatTime,finish,?_,⟨?_,halted⟩,?_⟩
  · have length := sumPayload_length input
    change parseTime+1+formatTime ≤ 100*(input.length+1)^1
    rw [pow_one]
    omega
  · have start : initial signedAdditionRoutine.program input = ⟨0,file input [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.integer.encode (value (sumPayload input).1 (sumPayload input).2) = _
    rw [sumPayload_value]
    rfl
end Counting.StackMachine.Signed
end
section
namespace Counting.StackMachine.AnchorDifference
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def file (first second input output result : List Bool) : Store 14 :=
  fun r=>if r=12 then first else if r=13 then second else if r=0 then input
    else if r=1 then output else if r=15 then result else []
def arguments (first second : List Bool) : List Bool :=
  false::(Encoding.frame first++true::Encoding.frame second)
abbrev prepare : Routine 14 := sequence (frameRoutine 13 13 0 14)
  (sequence (pushBit 0 true) (sequence (frameRoutine 13 12 0 14) (pushBit 0 false)))
def roles : Fin 12 ↪ Fin 16 := ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,
  by intro a b same;exact Fin.ext (congrArg (fun r:Fin 16=>r.val) same)⟩
abbrev calculate : Routine 14 := relocate (isolate Signed.signedAdditionRoutine) roles
abbrev emit : Routine 14 := sequence (prepend 15 (Encoding.natural.encode 1)) (move 13 1 15 14)
abbrev difference : Routine 14 := sequence prepare (sequence calculate emit)
theorem prepare_executes (first second result : List Bool) :
    Executes prepare (file first second [] [] result) (5*first.length+5*second.length+13)
      (file [] [] (arguments first second) [] result) := by
  have framedSecond := frame_executes_updates 13 (13:Fin 16) 0 14 (by decide) (by decide) (by decide)
    (file first second [] [] result) rfl
  have secondStore : Function.update (Function.update (file first second [] [] result) 13 []) 0
      (Encoding.frame second++[])=file first [] (Encoding.frame second) [] result := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*second.length+4)
    (Function.update (Function.update (file first second [] [] result) 13 []) 0 (Encoding.frame second++[])) at framedSecond
  rw [secondStore] at framedSecond
  have signedSecond := pushBit_executes (0:Fin 16) true (file first [] (Encoding.frame second) [] result)
  have signStore : Function.update (file first [] (Encoding.frame second) [] result) 0
      (true::Encoding.frame second)=file first [] (true::Encoding.frame second) [] result := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file first [] (Encoding.frame second) [] result) 0 (true::Encoding.frame second)) at signedSecond
  rw [signStore] at signedSecond
  have framedFirst := frame_executes_updates 13 (12:Fin 16) 0 14 (by decide) (by decide) (by decide)
    (file first [] (true::Encoding.frame second) [] result) rfl
  have firstStore : Function.update (Function.update (file first [] (true::Encoding.frame second) [] result) 12 []) 0
      (Encoding.frame first++true::Encoding.frame second)=
      file [] [] (Encoding.frame first++true::Encoding.frame second) [] result := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*first.length+4)
    (Function.update (Function.update (file first [] (true::Encoding.frame second) [] result) 12 []) 0
      (Encoding.frame first++true::Encoding.frame second)) at framedFirst
  rw [firstStore] at framedFirst
  have signedFirst := pushBit_executes (0:Fin 16) false
    (file [] [] (Encoding.frame first++true::Encoding.frame second) [] result)
  have finalStore : Function.update (file [] [] (Encoding.frame first++true::Encoding.frame second) [] result) 0
      (arguments first second)=file [] [] (arguments first second) [] result := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file [] [] (Encoding.frame first++true::Encoding.frame second) [] result) 0
      (arguments first second)) at signedFirst
  rw [finalStore] at signedFirst
  have composed := framedSecond.sequence (signedSecond.sequence (framedFirst.sequence signedFirst))
  convert composed using 1
  omega
theorem calculate_executes (input result : List Bool) :
    ∃ time  ≤  13*(100*(input.length+1)+input.length+3),
      Executes calculate (file [] [] input [] result) time
        (file [] [] [] (Signed.signedAdditionFunction input) result) := by
  obtain ⟨time,bounded,ran⟩ := isolate_executes Signed.signedAdditionRoutine _ _ Signed.signedAddition_computes input
  refine ⟨time,by simpa only [Complexity.polynomial,pow_one] using bounded,?_⟩
  apply relocate_executes_frame (isolate Signed.signedAdditionRoutine) roles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [roles,file,inputStore]
  · intro r;fin_cases r <;> simp [roles,file,outputStore]
  · intro r outside
    have n0 : r≠0 := by intro same;subst r;exact outside 0 rfl
    have n1 : r≠1 := by intro same;subst r;exact outside 1 rfl
    simp [file,n0,n1]
theorem emit_executes (word result : List Bool) :
    Executes emit (file [] [] [] word result) (6*word.length+11)
      (file [] [] [] [] (word++Encoding.natural.encode 1++result)) := by
  have denominator := prepend_executes (15:Fin 16) (Encoding.natural.encode 1) (file [] [] [] word result)
  have denStore : Function.update (file [] [] [] word result) 15 (Encoding.natural.encode 1++result)=
      file [] [] [] word (Encoding.natural.encode 1++result) := by funext r;fin_cases r <;> simp [file]
  change Executes _ _ 6 (Function.update (file [] [] [] word result) 15 (Encoding.natural.encode 1++result)) at denominator
  rw [denStore] at denominator
  have moved := move_executes 13 (1:Fin 16) 15 14 (by decide) (by decide) (by decide)
    (file [] [] [] word (Encoding.natural.encode 1++result)) rfl
  have movedStore : Function.update (Function.update (file [] [] [] word (Encoding.natural.encode 1++result)) 15
      (word++(Encoding.natural.encode 1++result))) 1 []=
      file [] [] [] [] (word++Encoding.natural.encode 1++result) := by
    funext r;fin_cases r <;> simp [file,List.append_assoc]
  change Executes _ _ (6*word.length+4)
    (Function.update (Function.update (file [] [] [] word (Encoding.natural.encode 1++result)) 15
      (word++(Encoding.natural.encode 1++result))) 1 []) at moved
  rw [movedStore] at moved
  convert denominator.sequence moved using 1
  omega
theorem signed_arguments (first second : Nat) :
    Signed.signedAdditionFunction (arguments first.bits second.bits)=Encoding.integer.encode ((first:Int)-second) := by
  have last : Encoding.unframe (Encoding.frame second.bits)=some (second.bits,[]) := by
    simpa using Encoding.unframe_frame second.bits []
  simp [Signed.signedAdditionFunction,Signed.parsedFirst,Signed.parsedSecond,Signed.operandSign,
    Signed.operandMagnitude,Signed.operandSuffix,Signed.value,arguments,unframePayload,unframeSuffix,
    Encoding.value_bits,Encoding.signedValue,sub_eq_add_neg,last]
theorem rational_int_encode (value : Int) :
    Encoding.rational.encode (value:Rat)=Encoding.integer.encode value++Encoding.natural.encode 1 := by
  simp [Encoding.rational_encode]
theorem difference_executes (first second : Nat) (result : List Bool) :
    ∃ time  ≤  10000*(first.size+second.size+1),
      Executes difference (file first.bits second.bits [] [] result) time
        (file [] [] [] [] (Encoding.rational.encode ((first:Rat)-second)++result)) := by
  let input := arguments first.bits second.bits
  have before := prepare_executes first.bits second.bits result
  obtain ⟨time,bounded,ran⟩ := calculate_executes input result
  have output := emit_executes (Signed.signedAdditionFunction input) result
  have composed := before.sequence (ran.sequence output)
  have resultWord : Signed.signedAdditionFunction input++Encoding.natural.encode 1=
      Encoding.rational.encode ((first:Rat)-second) := by
    rw [signed_arguments,←rational_int_encode]
    simp
  rw [resultWord] at composed
  refine ⟨_,?_,composed⟩
  have outputBound := computed_length_le Signed.signedAdditionRoutine _ _ Signed.signedAddition_computes input
  have inputLength : input.length=2*first.size+2*second.size+4 := by
    simp [input,arguments,Encoding.frame_length,Encoding.bits_length];omega
  simp only [Complexity.polynomial,pow_one] at outputBound
  simp only [Encoding.bits_length]
  omega
end Counting.StackMachine.AnchorDifference
end
section
namespace Counting.StackMachine.AnchorCoefficient
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def file (input query result level parent leader degree count successor flag : List Bool) : Store 32 :=
  fun r=>if r=0 then input else if r=21 then query else if r=22 then result
    else if r=23 then level else if r=24 then parent else if r=25 then leader
    else if r=26 then degree else if r=27 then count else if r=28 then successor
    else if r=32 then flag else []
def nodeRoles : Fin 9 ↪ Fin 34 := ⟨![0,23,24,25,26,1,2,3,4],by decide⟩
def findRoles : Fin 21 ↪ Fin 34 := ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,21,27,19,20],by decide⟩
def differenceRoles : Fin 16 ↪ Fin 34 := ⟨![1,2,3,4,5,6,7,8,9,10,11,12,27,26,30,22],by decide⟩
def equalityRoles : Fin 6 ↪ Fin 34 := ⟨![24,28,32,1,2,3],by decide⟩
abbrev readNode : Routine 32 := relocate AnchorNode.fields nodeRoles
abbrev findCount : Routine 32 := relocate AnchorFind.lookup findRoles
abbrev subtract : Routine 32 := relocate AnchorDifference.difference differenceRoles
abbrev prepareQuery : Routine 32 := sequence (ofProgram (ListPrograms.copyProgram 31 21 28 30))
  (DagValidation.incrementRoutine 31 31 28 30)
theorem readNode_executes (node : Executable.Node) (query : Nat) (suffix result : List Bool) :
    ∃ time  ≤  10*(Encoding.node.encode node++suffix).length+30,
      Executes readNode (file (Encoding.node.encode node++suffix) query.bits result [] [] [] [] [] [] []) time
        (file ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix) query.bits result
          node.level.bits (DagValidation.parentCode node).bits [node.leader] node.degree.bits [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := AnchorNode.fields_executes node suffix
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AnchorNode.fields nodeRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,AnchorNode.file,nodeRoles]
  · intro r;fin_cases r <;> simp [file,AnchorNode.file,nodeRoles,AnchorFind.edgeCodec]
  · intro r outside
    have n0 : r≠0 := by intro eq;subst r;exact outside 0 rfl
    have n23 : r≠23 := by intro eq;subst r;exact outside 1 rfl
    have n24 : r≠24 := by intro eq;subst r;exact outside 2 rfl
    have n25 : r≠25 := by intro eq;subst r;exact outside 3 rfl
    have n26 : r≠26 := by intro eq;subst r;exact outside 4 rfl
    simp [file,n0,n23,n24,n25,n26]
theorem findCount_executes (node : Executable.Node) (query : Nat) (suffix result : List Bool) :
    ∃ time  ≤  5000*(((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix).length+query.size+1)^3,
      Executes findCount
        (file ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix) query.bits result
          node.level.bits (DagValidation.parentCode node).bits [node.leader] node.degree.bits [] [] []) time
        (file suffix query.bits result node.level.bits (DagValidation.parentCode node).bits [node.leader]
          node.degree.bits (Executable.countFrom node query).bits [] []) := by
  obtain ⟨time,bounded,ran⟩ := AnchorFind.lookup_countFrom node query suffix
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AnchorFind.lookup findRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,AnchorFind.bank,findRoles]
  · intro r;fin_cases r <;> simp [file,AnchorFind.bank,findRoles]
  · intro r outside
    have n0 : r≠0 := by intro eq;subst r;exact outside 0 rfl
    have n27 : r≠27 := by intro eq;subst r;exact outside 18 rfl
    simp [file,n0,n27]
theorem prepareQuery_executes (store : Store 32) (query : Nat) (encoded : store 21=query.bits)
    (empty : store 28=[]) (scratch : store 30=[]) (counter : store 31=[]) :
    ∃ time  ≤  9*query.size+10,
      Executes prepareQuery store time (Function.update store 28 (query+1).bits) := by
  have copied := copy_executes 31 (21:Fin 34) 28 30 (by decide) (by decide) (by decide) store scratch
  rw [encoded,empty,List.append_nil] at copied
  let ready := Function.update store 28 query.bits
  obtain ⟨time,bounded,ran⟩ := DagValidation.increment_natural 31 (31:Fin 34) 28 30
    (by decide) (by decide) (by decide) ready (by simp [ready,counter]) (by simp [ready,scratch]) query (by simp [ready])
  have final : Function.update ready 28 (query+1).bits=Function.update store 28 (query+1).bits := by
    simp only [ready,Function.update_idem]
  rw [final] at ran
  refine ⟨5*query.bits.length+2+1+time,?_,copied.sequence ran⟩
  rw [Encoding.bits_length]
  omega
end Counting.StackMachine.AnchorCoefficient
end
section
namespace Counting.StackMachine.AnchorCoefficient
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev retainDegree : Routine 32 := sequence (Compare.preservingEquality 28 equalityRoles)
  (branchRoutine 32 (skip 32) (clear 26))
def chargedDegree (node : Executable.Node) (parent : Nat) : Nat :=
  if node.parent==some parent then node.degree else 0
def coefficient (node : Executable.Node) (parent : Nat) : Rat :=
  (Executable.countFrom node parent:Rat)-(chargedDegree node parent:Rat)
theorem parentCode_eq (node : Executable.Node) (parent : Nat) :
    DagValidation.parentCode node=parent+1 ↔ node.parent=some parent := by
  cases h : node.parent <;> simp [DagValidation.parentCode,h]
theorem degree_choice (node : Executable.Node) (parent : Nat) :
    (if (DagValidation.parentCode node).bits=(parent+1).bits then node.degree.bits else [])=
      (chargedDegree node parent).bits := by
  simp only [Encoding.bits_injective.eq_iff,parentCode_eq]
  by_cases equal : node.parent=some parent <;> simp [chargedDegree,equal]
theorem retainDegree_executes (store : Store 32) (one : store 1=[]) (two : store 2=[])
    (three : store 3=[]) (flag : store 32=[]) :
    ∃ time  ≤  6*((store 24).length+(store 28).length)+(store 26).length+14,
      Executes retainDegree store time
        (Function.update store 26 (if store 24=store 28 then store 26 else [])) := by
  have compared := Compare.preservingEquality_executes 28 equalityRoles store one two three
  have cost := Compare.preservingCost_le (store 24) (store 28)
  change Executes _ _ (Compare.preservingCost (store 24) (store 28))
    (Function.update store 32 (decide (store 24=store 28)::store 32)) at compared
  rw [flag] at compared
  have clearedFlag (bit : Bool) : Function.update (Function.update store 32 [bit]) 32 []=store := by
    simp only [Function.update_idem,←flag,Function.update_eq_self]
  by_cases equal : store 24=store 28
  · have truth : decide (store 24=store 28)=true := by simp [equal]
    rw [truth] at compared
    have branch := branch_executes_true (32:Fin 34) (skip 32) (clear 26)
      (Function.update store 32 [true]) store [] 0 (by simp)
      ((clearedFlag true).symm ▸ skip_executes store)
    have total := compared.sequence branch
    refine ⟨Compare.preservingCost (store 24) (store 28)+1+(1+0),by omega,?_⟩
    simpa only [retainDegree,if_pos equal,Function.update_eq_self] using total
  · have falsity : decide (store 24=store 28)=false := by simp [equal]
    rw [falsity] at compared
    have cleared := clear_executes (26:Fin 34) store
    have branch := branch_executes_false (32:Fin 34) (skip 32) (clear 26)
      (Function.update store 32 [false]) (Function.update store 26 []) [] _ (by simp)
      (by rw [clearedFlag];exact cleared)
    have total := compared.sequence branch
    refine ⟨Compare.preservingCost (store 24) (store 28)+1+(1+((store 26).length+1)),by omega,?_⟩
    simpa only [retainDegree,if_neg equal] using total
theorem subtract_executes (count degree : Nat) (input query result level parent leader successor flag : List Bool) :
    ∃ time  ≤  10000*(count.size+degree.size+1),
      Executes subtract (file input query result level parent leader degree.bits count.bits successor flag) time
        (file input query (Encoding.rational.encode ((count:Rat)-degree)++result)
          level parent leader [] [] successor flag) := by
  obtain ⟨time,bounded,ran⟩ := AnchorDifference.difference_executes count degree result
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AnchorDifference.difference differenceRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,AnchorDifference.file,differenceRoles]
  · intro r;fin_cases r <;> simp [file,AnchorDifference.file,differenceRoles]
  · intro r outside
    have n22 : r≠22 := by intro eq;subst r;exact outside 15 rfl
    have n26 : r≠26 := by intro eq;subst r;exact outside 13 rfl
    have n27 : r≠27 := by intro eq;subst r;exact outside 12 rfl
    simp [file,n22,n26,n27]
end Counting.StackMachine.AnchorCoefficient
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
variable {ell N t : ℕ} {H : FullHistory t} {k : Counts}
theorem Certificate.selected_subset_initial (cert : Certificate ell N t H k) (r : ℕ) :
    cert.selected r ⊆ cert.selected 0 := by
  induction r with
  | zero => exact Finset.Subset.refl _
  | succ r ih => exact (cert.selected_nested r).trans ih
theorem Certificate.total_le_initial (cert : Certificate ell N t H k) (r : ℕ) :
    (∑ u ∈ levels t H r, k r u) ≤ ∑ u ∈ levels t H 0, k 0 u := by
  rw [← cert.selected_card r, ← cert.selected_card 0]
  exact Finset.card_le_card (cert.selected_subset_initial r)
theorem initial_total_eq : (∑ u ∈ levels t H 0, k 0 u) =
    initialCount (levels t H) k true + initialCount (levels t H) k false := by
  classical
  letI : Fintype (FullHistory 0) := inferInstanceAs (Fintype Bool)
  calc
    _ = ∑ u : FullHistory 0, if u ∈ levels t H 0 then k 0 u else 0 := by
      rw [← Finset.sum_filter]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      erw [Fintype.sum_bool]
      unfold initialCount
      congr 1 <;> exact if_congr Iff.rfl rfl rfl
theorem Certificate.initial_total_positive (cert : Certificate ell N t H k) :
    0 < ∑ u ∈ levels t H 0, k 0 u := by
  obtain ⟨u, hu⟩ := levels_nonempty (H := H) 0 (Nat.zero_le t)
  exact lt_of_lt_of_le (cert.positive 0 (Nat.zero_le t) u hu)
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hu)
theorem Certificate.hidden_positive_of_open (cert : Certificate ell N t H k)
    (openSupport : (∑ u ∈ levels t H 0, k 0 u) < N) (r : ℕ) :
    0 < hidden N (levels t H) k r := by
  have := cert.total_le_initial (r + 1)
  unfold hidden
  omega
noncomputable def openRoundEquiv (N N' : ℕ) (visible : Levels) (k : Counts) (r : ℕ)
    (old : 0 < hidden N visible k r) (new : 0 < hidden N' visible k r) :
    RoundVertex N visible k r ≃ RoundVertex N' visible k r :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (finCongr (by simp [outsideSize, old, new])))
theorem open_roundArc_iff (N N' : ℕ) (visible : Levels) (k : Counts) (r : ℕ)
    (old : 0 < hidden N visible k r) (new : 0 < hidden N' visible k r)
    (x y : RoundVertex N visible k r) :
    roundArc N' visible k r (openRoundEquiv N N' visible k r old new x)
      (openRoundEquiv N N' visible k r old new y) ↔ roundArc N visible k r x y := by
  rcases x with v | u | j <;> rcases y with w | z | i
  all_goals rfl
theorem open_round_connected (N N' : ℕ) (visible : Levels) (k : Counts) (r : ℕ)
    (old : 0 < hidden N visible k r) (new : 0 < hidden N' visible k r)
    (connected : StronglyConnected (roundArc N visible k r)) :
    StronglyConnected (roundArc N' visible k r) := by
  let e := openRoundEquiv N N' visible k r old new
  have liftPath : ∀ x y, Relation.ReflTransGen (roundArc N visible k r) x y →
      Relation.ReflTransGen (roundArc N' visible k r) (e x) (e y) := by
    intro x y path
    induction path with
    | refl => exact .refl
    | @tail y z p edge ih => exact ih.tail ((open_roundArc_iff N N' visible k r old new y z).mpr edge)
  intro x y
  simpa only [Equiv.apply_symm_apply] using liftPath (e.symm x) (e.symm y) (connected _ _)
theorem Certificate.at_open_order (cert : Certificate ell N t H k)
    (openSupport : (∑ u ∈ levels t H 0, k 0 u) < N)
    (N' : ℕ) (leaders : ell ≤ N')
    (ordinary : initialCount (levels t H) k false ≤ N' - ell)
    (newOpen : (∑ u ∈ levels t H 0, k 0 u) < N') : Certificate ell N' t H k where
  leaders_positive := cert.leaders_positive
  order_ge_leaders := leaders
  positive := cert.positive
  bottom_one := cert.bottom_one
  initial_leaders := cert.initial_leaders
  initial_nonleaders := ordinary
  parent_visible := cert.parent_visible
  refinement := cert.refinement
  balance_full := by
    intro r _ zero
    have := cert.total_le_initial (r + 1)
    unfold hidden at zero
    omega
  balance_no_leaving := by
    intro r before _ u hu noLeaving
    exact cert.balance_no_leaving r before (cert.hidden_positive_of_open openSupport r) u hu noLeaving
  connected := by
    intro r before _
    have newHidden : 0 < hidden N' (levels t H) k r := by
      have := cert.total_le_initial (r + 1)
      unfold hidden
      omega
    have oldMany : 1 < N := by have := cert.initial_total_positive; omega
    exact open_round_connected N N' (levels t H) k r
      (cert.hidden_positive_of_open openSupport r) newHidden (cert.connected r before oldMany)
theorem Certificate.pump (cert : Certificate ell N t H k)
    (openSupport : (∑ u ∈ levels t H 0, k 0 u) < N) (extra : ℕ) :
    Certificate ell (N + extra) t H k := by
  apply cert.at_open_order openSupport (N + extra)
  · exact cert.order_ge_leaders.trans (Nat.le_add_right N extra)
  · exact cert.initial_nonleaders.trans (Nat.sub_le_sub_right (Nat.le_add_right N extra) ell)
  · omega
theorem Certificate.eventual (cert : Certificate ell N t H k)
    (openSupport : (∑ u ∈ levels t H 0, k 0 u) < N) (extra : ℕ) :
    Certificate ell (ell + initialCount (levels t H) k false + 1 + extra) t H k := by
  apply cert.at_open_order openSupport
  · omega
  · omega
  · rw [initial_total_eq]
    have := cert.initial_leaders
    omega
theorem Certificate.eventual_threshold_le (_cert : Certificate ell N t H k) (K : ℕ)
    (bounded : (∑ u ∈ levels t H 0, k 0 u) ≤ K) :
    ell + initialCount (levels t H) k false + 1 ≤ K + ell + 1 := by
  rw [initial_total_eq] at bounded
  omega
theorem actual_counts_open {V : Type} [Fintype V]
    (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ) (observer : V)
    (proper : causalSupport G 0 t observer ≠ Finset.univ) :
    (∑ u ∈ levels t (history G leader t observer) 0, selectedCounts G leader t observer 0 u) < Fintype.card V := by
  rw [selectedCounts_total G leader t observer 0 (Nat.zero_le t)]
  have neq : (supportAt G t observer 0).card ≠ Fintype.card V :=
    fun eq => proper ((Finset.card_eq_iff_eq_univ _).mp eq)
  exact lt_of_le_of_ne (Finset.card_le_univ _) neq
theorem pumped_certificate_of_actual {V : Type} [Fintype V]
    (G : ℕ → V → V → ℕ) (leader : V → Bool) {ell : ℕ} (valid : Admissible ell G leader)
    (t : ℕ) (observer : V) (proper : causalSupport G 0 t observer ≠ Finset.univ) (extra : ℕ) :
    Certificate ell (Fintype.card V + extra) t (history G leader t observer)
      (selectedCounts G leader t observer) :=
  (certificate_of_actual G leader valid t observer).pump (actual_counts_open G leader t observer proper) extra
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal PaperHistory
noncomputable def nodeCount (t : ℕ) (H : FullHistory t) : ℕ :=
  ∑ r ∈ Finset.range (t + 1), (levels t H r).card
noncomputable def maxRed (t : ℕ) (H : FullHistory t) : ℕ :=
  (Finset.range t).sup (fun r => (levels t H r).sup (fun u =>
    (levels t H (r + 1)).sup (fun v => red r u v)))
noncomputable def maxDegree (t : ℕ) (H : FullHistory t) : ℕ :=
  (Finset.range t).sup (fun r => (levels t H (r + 1)).sup (fun v => degree r v))
noncomputable def maxLabel (ell t : ℕ) (H : FullHistory t) : ℕ :=
  max ell (max (maxRed t H) (maxDegree t H))
noncomputable def supportBound (ell t : ℕ) (H : FullHistory t) : ℕ :=
  (1 + nodeCount t H * maxLabel ell t H) ^ t
theorem red_le_maxLabel (ell t : ℕ) (H : FullHistory t) (r : ℕ) (before : r < t)
    (u : FullHistory r) (hu : u ∈ levels t H r)
    (v : FullHistory (r + 1)) (hv : v ∈ levels t H (r + 1)) :
    red r u v ≤ maxLabel ell t H := by
  have redBound : red r u v ≤ maxRed t H :=
    (Finset.le_sup (f := red r u) hv).trans
      ((Finset.le_sup (f := fun u => (levels t H (r + 1)).sup (red r u)) hu).trans
        (Finset.le_sup (f := fun r => (levels t H r).sup (fun u =>
          (levels t H (r + 1)).sup (red r u))) (Finset.mem_range.mpr before)))
  exact redBound.trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
theorem degree_le_maxLabel (ell t : ℕ) (H : FullHistory t) (r : ℕ) (before : r < t)
    (v : FullHistory (r + 1)) (hv : v ∈ levels t H (r + 1)) :
    degree r v ≤ maxLabel ell t H := by
  have degreeBound : degree r v ≤ maxDegree t H :=
    (Finset.le_sup (f := degree r) hv).trans
      (Finset.le_sup (f := fun r => (levels t H (r + 1)).sup (degree r)) (Finset.mem_range.mpr before))
  exact degreeBound.trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ) (observer : V)
theorem nodeCount_actual : nodeCount t (history G leader t observer) =
    SupportBound.vistaNodeCount G leader t observer := by
  apply Finset.sum_congr rfl
  intro r hr
  rw [levels_eq_image G leader t r (by have := Finset.mem_range.mp hr; omega) observer]
  exact Finset.card_image_of_injective _ (nodeHistory_injective G leader r)
theorem actual_red_le_maxLabel (ell r : ℕ) (before : r < t)
    (u : Node G leader r) (hu : u ∈ visibleNodes G leader r (t - r) observer)
    (v : Node G leader (r + 1)) (hv : v ∈ visibleNodes G leader (r + 1) (t - (r + 1)) observer) :
    redMultiplicity G leader r u v ≤ maxLabel ell t (history G leader t observer) := by
  have old : nodeHistory G leader r u ∈ levels t (history G leader t observer) r := by
    rw [levels_eq_image G leader t r (by omega) observer]
    exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
  have new : nodeHistory G leader (r + 1) v ∈ levels t (history G leader t observer) (r + 1) := by
    rw [levels_eq_image G leader t (r + 1) (by omega) observer]
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  simpa only [nodeHistory_red] using red_le_maxLabel ell t (history G leader t observer) r before _ old _ new
theorem initial_support_le_bound (ell : ℕ) :
    (causalSupport G 0 t observer).card ≤ supportBound ell t (history G leader t observer) := by
  have bound := SupportBound.initial_support_bound_of_vista_labels G leader t observer
    (maxLabel ell t (history G leader t observer)) (actual_red_le_maxLabel G leader t observer ell)
  simpa only [supportBound, nodeCount_actual] using bound
theorem selected_initial_le_bound (ell : ℕ) :
    (∑ u ∈ levels t (history G leader t observer) 0, selectedCounts G leader t observer 0 u) ≤
      supportBound ell t (history G leader t observer) := by
  rw [selectedCounts_total G leader t observer 0 (Nat.zero_le t)]
  exact initial_support_le_bound G leader t observer ell
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
def spectrum (ell : ℕ) {t : ℕ} (H : FullHistory t) : Set ℕ :=
  {N | Realizable ell N H}
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) {ell : ℕ}
theorem pumping_of_open_realization (valid : Admissible ell G leader) (t : ℕ) (observer : V)
    (proper : causalSupport G 0 t observer ≠ Finset.univ) (N' : ℕ) (larger : Fintype.card V ≤ N') :
    Realizable ell N' (history G leader t observer) := by
  have cert := pumped_certificate_of_actual G leader valid t observer proper (N' - Fintype.card V)
  rw [Nat.add_sub_of_le larger] at cert
  exact cert.realizable
theorem eventual_of_open_realization (valid : Admissible ell G leader) (t : ℕ) (observer : V)
    (proper : causalSupport G 0 t observer ≠ Finset.univ) :
    ∃ threshold ≤ supportBound ell t (history G leader t observer) + ell + 1,
      ∀ N', threshold ≤ N' → Realizable ell N' (history G leader t observer) := by
  let cert := certificate_of_actual G leader valid t observer
  let threshold := ell + initialCount (levels t (history G leader t observer))
    (selectedCounts G leader t observer) false + 1
  refine ⟨threshold, cert.eventual_threshold_le _ (selected_initial_le_bound G leader t observer ell), ?_⟩
  intro N' larger
  have next := cert.eventual (actual_counts_open G leader t observer proper) (N' - threshold)
  change Certificate ell (threshold + (N' - threshold)) t (history G leader t observer)
    (selectedCounts G leader t observer) at next
  rw [Nat.add_sub_of_le larger] at next
  exact next.realizable
variable {N t : ℕ} {H : FullHistory t}
theorem Realizable.eventual_of_large (realizable : Realizable ell N H)
    (large : supportBound ell t H < N) :
    ∃ threshold ≤ supportBound ell t H + ell + 1,
      ∀ N', threshold ≤ N' → Realizable ell N' H := by
  obtain ⟨A, finite, G, leader, observer, order, valid, hist⟩ := realizable
  letI : Fintype A := finite
  have proper : causalSupport G 0 t observer ≠ Finset.univ := by
    intro closed
    have bound := initial_support_le_bound G leader t observer ell
    rw [closed, Finset.card_univ, order, hist] at bound
    omega
  simpa only [hist] using eventual_of_open_realization G leader valid t observer proper
theorem bounded_or_eventual (ell : ℕ) {t : ℕ} (H : FullHistory t) :
    (∀ N, Realizable ell N H → N ≤ supportBound ell t H) ∨
      ∃ threshold ≤ supportBound ell t H + ell + 1,
        ∀ N, threshold ≤ N → Realizable ell N H := by
  classical
  by_cases bounded : ∀ N, Realizable ell N H → N ≤ supportBound ell t H
  · exact Or.inl bounded
  · push Not at bounded
    obtain ⟨N, realizes, large⟩ := bounded
    exact Or.inr (realizes.eventual_of_large large)
theorem bounded_compatible_orders (ell : ℕ) {t : ℕ} (H : FullHistory t)
    (multiple : ∃ N₁ N₂, N₁ ≠ N₂ ∧ Realizable ell N₁ H ∧ Realizable ell N₂ H) :
    ∃ N₁ N₂, N₁ ≠ N₂ ∧ N₁ ≤ supportBound ell t H + ell + 2 ∧
      N₂ ≤ supportBound ell t H + ell + 2 ∧ Realizable ell N₁ H ∧ Realizable ell N₂ H := by
  rcases bounded_or_eventual ell H with bounded | ⟨threshold, small, eventual⟩
  · obtain ⟨N₁, N₂, different, first, second⟩ := multiple
    exact ⟨N₁, N₂, different, by have := bounded N₁ first; omega,
      by have := bounded N₂ second; omega, first, second⟩
  · refine ⟨supportBound ell t H + ell + 1, supportBound ell t H + ell + 2,
      by omega, by omega, by omega, eventual _ small, eventual _ (by omega)⟩
theorem spectrum_finite_or_cofinite (ell : ℕ) {t : ℕ} (H : FullHistory t) :
    (spectrum ell H).Finite ∨ (spectrum ell H)ᶜ.Finite := by
  rcases bounded_or_eventual ell H with bounded | ⟨threshold, _, eventual⟩
  · exact Or.inl ((Set.finite_Iic _).subset (fun _ h => bounded _ h))
  · apply Or.inr
    apply (Set.finite_Iio threshold).subset
    intro N outside
    by_contra hn
    exact outside (eventual N (by exact Nat.le_of_not_gt hn))
end Counting.Realizability
end
section
namespace Counting.SupportBitLength
theorem base_le_two_pow (nu M L : Nat) (nodes : nu ≤ L) (label : Nat.size M ≤ L) :
    1 + nu * M ≤ 2 ^ (2 * L) := by
  have hnu : nu < 2 ^ L := nodes.trans_lt Nat.lt_two_pow_self
  have hM : M < 2 ^ L := Nat.size_le.mp label
  have hproduct := Nat.mul_lt_mul_of_lt_of_lt hnu hM
  have hp : (2 : Nat) ^ L * 2 ^ L = 2 ^ (2 * L) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hp] at hproduct
  omega
theorem support_power_le_two_pow (nu M t L : Nat)
    (nodes : nu ≤ L) (label : Nat.size M ≤ L) :
    (1 + nu * M) ^ t ≤ 2 ^ (2 * L * t) := by
  simpa only [pow_mul] using Nat.pow_le_pow_left (base_le_two_pow nu M L nodes label) t
theorem support_power_size_le (nu M t L : Nat)
    (nodes : nu ≤ L) (label : Nat.size M ≤ L) :
    Nat.size ((1 + nu * M) ^ t) ≤ 2 * L * t + 1 := by
  have h := Nat.size_le_size (support_power_le_two_pow nu M t L nodes label)
  simpa only [Nat.size_pow] using h
theorem compatible_order_size_le (nu M t ell L : Nat)
    (nodes : nu ≤ L) (label : Nat.size M ≤ L) (leaders : Nat.size ell ≤ L) :
    Nat.size ((1 + nu * M) ^ t + ell + 2) ≤ 2 * L * t + L + 3 := by
  let E := 2 * L * t + L + 1
  have hK : (1 + nu * M) ^ t ≤ 2 ^ E :=
    (support_power_le_two_pow nu M t L nodes label).trans
      (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
  have hell : ell < 2 ^ E := (Nat.size_le.mp leaders).trans_le
    (Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega))
  have htwo : 2 ≤ (2 : Nat) ^ E := by
    have h := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ E by dsimp [E]; omega)
    simpa using h
  have hpositive : 0 < (2 : Nat) ^ E := by positivity
  have hsum : (1 + nu * M) ^ t + ell + 2 < 2 ^ (E + 2) := by
    rw [pow_add]
    norm_num
    omega
  have hsize := Nat.size_le.mpr hsum
  simpa [E, Nat.add_assoc] using hsize
theorem support_power_size_polynomial (nu M t L : Nat)
    (depth : t ≤ L) (nodes : nu ≤ L) (label : Nat.size M ≤ L) :
    Nat.size ((1 + nu * M) ^ t) ≤ 2 * (L + 1) ^ 2 + 1 := by
  apply (support_power_size_le nu M t L nodes label).trans
  have hmul := Nat.mul_le_mul_left (2 * L) depth
  nlinarith
theorem compatible_order_size_polynomial (nu M t ell L : Nat)
    (depth : t ≤ L) (nodes : nu ≤ L)
    (label : Nat.size M ≤ L) (leaders : Nat.size ell ≤ L) :
    Nat.size ((1 + nu * M) ^ t + ell + 2) ≤ 2 * (L + 1) ^ 2 + 1 := by
  apply (compatible_order_size_le nu M t ell L nodes label leaders).trans
  have hmul := Nat.mul_le_mul_left (2 * L) depth
  nlinarith
theorem order_size_polynomial (N nu M t ell L : Nat)
    (orderBound : N ≤ (1 + nu * M) ^ t + ell + 2)
    (depth : t ≤ L) (nodes : nu ≤ L)
    (label : Nat.size M ≤ L) (leaders : Nat.size ell ≤ L) :
    Nat.size N ≤ 2 * (L + 1) ^ 2 + 1 :=
  (Nat.size_le_size orderBound).trans
    (compatible_order_size_polynomial nu M t ell L depth nodes label leaders)
theorem compatible_order_size_polynomial_of_leaders_le_max (nu M t ell L : Nat)
    (depth : t ≤ L) (nodes : nu ≤ L)
    (label : Nat.size M ≤ L) (leaders : ell ≤ M) :
    Nat.size ((1 + nu * M) ^ t + ell + 2) ≤ 2 * (L + 1) ^ 2 + 1 :=
  compatible_order_size_polynomial nu M t ell L depth nodes label
    ((Nat.size_le_size leaders).trans label)
theorem compatible_order_bits_length_polynomial (nu M t ell L : Nat)
    (depth : t ≤ L) (nodes : nu ≤ L)
    (label : Nat.size M ≤ L) (leaders : Nat.size ell ≤ L) :
    ((1 + nu * M) ^ t + ell + 2).bits.length ≤ 2 * (L + 1) ^ 2 + 1 := by
  simpa only [Nat.size_eq_bits_len] using
    compatible_order_size_polynomial nu M t ell L depth nodes label leaders
theorem causal_support_size_polynomial {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t r : Nat)
    (observer : V) (nu M L : Nat) (within : r ≤ t)
    (depth : t ≤ L) (nodeLength : nu ≤ L) (labelLength : Nat.size M ≤ L)
    (nodes : ∀ k, k < t → (visibleNodes G leader k (t - k) observer).card ≤ nu)
    (labels : ∀ k, k < t → ∀ old ∈ visibleNodes G leader k (t - k) observer,
      ∀ new ∈ visibleNodes G leader (k + 1) (t - (k + 1)) observer,
        DirectedCounting.PaperHistory.redMultiplicity G leader k old new ≤ M) :
    Nat.size (causalSupport G r (t - r) observer).card ≤ 2 * (L + 1) ^ 2 + 1 := by
  have hsupport := SupportBound.all_supports_card_le_initial_bound
    G leader t r observer nu M within nodes labels
  exact (Nat.size_le_size hsupport).trans
    (support_power_size_polynomial nu M t L depth nodeLength labelLength)
end Counting.SupportBitLength
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
noncomputable def countPayloadBits (t : ℕ) (H : FullHistory t) (k : Counts) : ℕ :=
  ∑ r ∈ Finset.range (t + 1), ∑ u ∈ levels t H r, Nat.size (k r u)
variable {ell N t : ℕ} {H : FullHistory t} {k : Counts}
theorem Certificate.count_payload_bound (cert : Certificate ell N t H k) :
    countPayloadBits t H k ≤ nodeCount t H * Nat.size N := by
  calc
    _ ≤ ∑ r ∈ Finset.range (t + 1), (levels t H r).card * Nat.size N := by
      apply Finset.sum_le_sum
      intro r _
      calc
        _ ≤ ∑ _u ∈ levels t H r, Nat.size N :=
          Finset.sum_le_sum (fun u hu => Nat.size_le_size (cert.count_le_order r ⟨u, hu⟩))
        _ = _ := by simp
    _ = _ := by
      unfold nodeCount
      rw [Finset.sum_mul]
theorem bounded_order_bits (ell N t : ℕ) (H : FullHistory t) (L : ℕ)
    (order : N ≤ supportBound ell t H + ell + 2)
    (depth : t ≤ L) (nodes : nodeCount t H ≤ L) (labels : Nat.size (maxLabel ell t H) ≤ L) :
    Nat.size N ≤ 2 * (L + 1) ^ 2 + 1 := by
  apply SupportBitLength.order_size_polynomial N (nodeCount t H) (maxLabel ell t H) t ell L order depth nodes labels
  exact (Nat.size_le_size (Nat.le_max_left ell _)).trans labels
theorem Certificate.bounded_count_payload (cert : Certificate ell N t H k) (L : ℕ)
    (order : N ≤ supportBound ell t H + ell + 2)
    (depth : t ≤ L) (nodes : nodeCount t H ≤ L) (labels : Nat.size (maxLabel ell t H) ≤ L) :
    countPayloadBits t H k ≤ L * (2 * (L + 1) ^ 2 + 1) :=
  cert.count_payload_bound.trans (Nat.mul_le_mul nodes (bounded_order_bits ell N t H L order depth nodes labels))
theorem polynomial_count_witnesses (ell t : ℕ) (H : FullHistory t) (L : ℕ)
    (depth : t ≤ L) (nodes : nodeCount t H ≤ L) (labels : Nat.size (maxLabel ell t H) ≤ L)
    (multiple : ∃ N₁ N₂, N₁ ≠ N₂ ∧ Realizable ell N₁ H ∧ Realizable ell N₂ H) :
    ∃ N₁ N₂ k₁ k₂, N₁ ≠ N₂ ∧ Certificate ell N₁ t H k₁ ∧ Certificate ell N₂ t H k₂ ∧
      Nat.size N₁ ≤ 2 * (L + 1) ^ 2 + 1 ∧ Nat.size N₂ ≤ 2 * (L + 1) ^ 2 + 1 ∧
      countPayloadBits t H k₁ ≤ L * (2 * (L + 1) ^ 2 + 1) ∧
      countPayloadBits t H k₂ ≤ L * (2 * (L + 1) ^ 2 + 1) := by
  obtain ⟨N₁, N₂, different, firstBound, secondBound, first, second⟩ := bounded_compatible_orders ell H multiple
  obtain ⟨k₁, firstCert⟩ := first.exists_certificate
  obtain ⟨k₂, secondCert⟩ := second.exists_certificate
  exact ⟨N₁, N₂, k₁, k₂, different, firstCert, secondCert,
    bounded_order_bits ell N₁ t H L firstBound depth nodes labels,
    bounded_order_bits ell N₂ t H L secondBound depth nodes labels,
    firstCert.bounded_count_payload L firstBound depth nodes labels,
    secondCert.bounded_count_payload L secondBound depth nodes labels⟩
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
def AtMostOneVista (ell : ℕ) {t : ℕ} (H : FullHistory t) : Prop :=
  (spectrum ell H).Subsingleton
theorem not_atMostOne_iff_two (ell : ℕ) {t : ℕ} (H : FullHistory t) :
    ¬ AtMostOneVista ell H ↔
      ∃ N₁ N₂, N₁ ≠ N₂ ∧ Realizable ell N₁ H ∧ Realizable ell N₂ H := by
  classical
  constructor
  · intro notUnique
    by_contra noTwo
    apply notUnique
    intro N₁ first N₂ second
    by_contra different
    exact noTwo ⟨N₁, N₂, different, first, second⟩
  · rintro ⟨N₁, N₂, different, first, second⟩ unique
    exact different (unique first second)
theorem not_atMostOne_iff_certificates (ell : ℕ) {t : ℕ} (H : FullHistory t) :
    ¬ AtMostOneVista ell H ↔
      ∃ N₁ N₂ k₁ k₂, N₁ ≠ N₂ ∧ N₁ ≤ supportBound ell t H + ell + 2 ∧
        N₂ ≤ supportBound ell t H + ell + 2 ∧ Certificate ell N₁ t H k₁ ∧ Certificate ell N₂ t H k₂ := by
  constructor
  · intro no
    obtain ⟨N₁, N₂, different, firstBound, secondBound, first, second⟩ :=
      bounded_compatible_orders ell H ((not_atMostOne_iff_two ell H).mp no)
    obtain ⟨k₁, firstCert⟩ := first.exists_certificate
    obtain ⟨k₂, secondCert⟩ := second.exists_certificate
    exact ⟨N₁, N₂, k₁, k₂, different, firstBound, secondBound, firstCert, secondCert⟩
  · rintro ⟨N₁, N₂, k₁, k₂, different, _, _, firstCert, secondCert⟩
    exact (not_atMostOne_iff_two ell H).mpr ⟨N₁, N₂, different, firstCert.realizable, secondCert.realizable⟩
theorem not_atMostOne_iff_alternate {ell n t : ℕ} {H : FullHistory t}
    (actual : Realizable ell n H) :
    ¬ AtMostOneVista ell H ↔
      ∃ N k, N ≠ n ∧ N ≤ supportBound ell t H + ell + 2 ∧ Certificate ell N t H k := by
  classical
  constructor
  · intro no
    obtain ⟨N₁, N₂, k₁, k₂, different, firstBound, secondBound, firstCert, secondCert⟩ :=
      (not_atMostOne_iff_certificates ell H).mp no
    by_cases first : N₁ = n
    · exact ⟨N₂, k₂, by intro eq; exact different (first.trans eq.symm), secondBound, secondCert⟩
    · exact ⟨N₁, k₁, first, firstBound, firstCert⟩
  · rintro ⟨N, k, different, _, cert⟩ unique
    exact different (unique cert.realizable actual)
variable {V : Type} [Fintype V]
variable (ell : ℕ) (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ)
def SomeAgentKnows : Prop :=
  Admissible ell G leader ∧ ∃ a, AtMostOneVista ell (history G leader t a)
theorem someAgentKnows_false_of_invalid (invalid : ¬ Admissible ell G leader) :
    ¬ SomeAgentKnows ell G leader t := fun knows => invalid knows.1
theorem actual_history_realizable (valid : Admissible ell G leader) (a : V) :
    Realizable ell (Fintype.card V) (history G leader t a) :=
  ⟨V, inferInstance, G, leader, a, rfl, valid, rfl⟩
theorem not_someAgentKnows_iff_each (valid : Admissible ell G leader) :
    ¬ SomeAgentKnows ell G leader t ↔ ∀ a, ¬ AtMostOneVista ell (history G leader t a) := by
  constructor
  · intro no a unique
    exact no ⟨valid, a, unique⟩
  · rintro every ⟨_, a, unique⟩
    exact every a unique
theorem not_someAgentKnows_iff_certificates (valid : Admissible ell G leader) :
    ¬ SomeAgentKnows ell G leader t ↔
      ∃ orders : V → ℕ, ∃ counts : V → Counts, ∀ a,
        orders a ≠ Fintype.card V ∧
        orders a ≤ supportBound ell t (history G leader t a) + ell + 2 ∧
        Certificate ell (orders a) t (history G leader t a) (counts a) := by
  classical
  rw [not_someAgentKnows_iff_each ell G leader t valid]
  constructor
  · intro every
    have witnesses : ∀ a, ∃ N k, N ≠ Fintype.card V ∧
        N ≤ supportBound ell t (history G leader t a) + ell + 2 ∧
        Certificate ell N t (history G leader t a) k := fun a =>
      (not_atMostOne_iff_alternate (actual_history_realizable ell G leader t valid a)).mp (every a)
    choose orders counts proof using witnesses
    exact ⟨orders, counts, proof⟩
  · rintro ⟨orders, counts, proof⟩ a
    exact (not_atMostOne_iff_alternate (actual_history_realizable ell G leader t valid a)).mpr
      ⟨orders a, counts a, proof a⟩
theorem not_someAgentKnows_iff_invalid_or_certificates :
    ¬ SomeAgentKnows ell G leader t ↔
      ¬ Admissible ell G leader ∨
        ∃ orders : V → ℕ, ∃ counts : V → Counts, ∀ a,
          orders a ≠ Fintype.card V ∧
          orders a ≤ supportBound ell t (history G leader t a) + ell + 2 ∧
          Certificate ell (orders a) t (history G leader t a) (counts a) := by
  classical
  by_cases valid : Admissible ell G leader
  · simpa only [valid, not_true_eq_false, false_or] using
      not_someAgentKnows_iff_certificates ell G leader t valid
  · simp only [valid, not_false_eq_true, true_or, iff_true]
    exact someAgentKnows_false_of_invalid ell G leader t valid
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
open DirectedCounting TimingProtocolLocal
theorem vista_complement_polynomial_witnesses (ell t : ℕ) (H : FullHistory t) (L : ℕ)
    (depth : t ≤ L) (nodes : nodeCount t H ≤ L) (labels : Nat.size (maxLabel ell t H) ≤ L)
    (no : ¬ AtMostOneVista ell H) :
    ∃ N₁ N₂ k₁ k₂, N₁ ≠ N₂ ∧ Certificate ell N₁ t H k₁ ∧ Certificate ell N₂ t H k₂ ∧
      Nat.size N₁ ≤ 2 * (L + 1) ^ 2 + 1 ∧ Nat.size N₂ ≤ 2 * (L + 1) ^ 2 + 1 ∧
      countPayloadBits t H k₁ ≤ L * (2 * (L + 1) ^ 2 + 1) ∧
      countPayloadBits t H k₂ ≤ L * (2 * (L + 1) ^ 2 + 1) :=
  polynomial_count_witnesses ell t H L depth nodes labels ((not_atMostOne_iff_two ell H).mp no)
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool) (t : ℕ)
noncomputable def networkWitnessPayload (orders : V → ℕ) (counts : V → Counts) : ℕ :=
  ∑ a : V, (Nat.size (orders a) + countPayloadBits t (history G leader t a) (counts a))
theorem network_complement_polynomial_witnesses (ell : ℕ) (valid : Admissible ell G leader)
    (no : ¬ SomeAgentKnows ell G leader t) (L : ℕ)
    (depth : t ≤ L)
    (nodes : ∀ a, nodeCount t (history G leader t a) ≤ L)
    (labels : ∀ a, Nat.size (maxLabel ell t (history G leader t a)) ≤ L) :
    ∃ orders : V → ℕ, ∃ counts : V → Counts,
      (∀ a, orders a ≠ Fintype.card V ∧
        Certificate ell (orders a) t (history G leader t a) (counts a)) ∧
      (∀ a, Nat.size (orders a) ≤ 2 * (L + 1) ^ 2 + 1) ∧
      (∀ a, countPayloadBits t (history G leader t a) (counts a) ≤ L * (2 * (L + 1) ^ 2 + 1)) ∧
      networkWitnessPayload G leader t orders counts ≤
        Fintype.card V * ((L + 1) * (2 * (L + 1) ^ 2 + 1)) := by
  obtain ⟨orders, counts, proof⟩ := (not_someAgentKnows_iff_certificates ell G leader t valid).mp no
  have orderBits (a : V) : Nat.size (orders a) ≤ 2 * (L + 1) ^ 2 + 1 :=
    bounded_order_bits ell (orders a) t (history G leader t a) L (proof a).2.1 depth (nodes a) (labels a)
  have countBits (a : V) : countPayloadBits t (history G leader t a) (counts a) ≤ L * (2 * (L + 1) ^ 2 + 1) :=
    (proof a).2.2.bounded_count_payload L (proof a).2.1 depth (nodes a) (labels a)
  refine ⟨orders, counts, fun a => ⟨(proof a).1, (proof a).2.2⟩, orderBits, countBits, ?_⟩
  calc
    _ ≤ ∑ _a : V, (L + 1) * (2 * (L + 1) ^ 2 + 1) := by
      apply Finset.sum_le_sum
      intro a _
      have := Nat.add_le_add (orderBits a) (countBits a)
      nlinarith
    _ = _ := by simp
theorem network_complement_payload_polynomial (ell : ℕ) (valid : Admissible ell G leader)
    (no : ¬ SomeAgentKnows ell G leader t) (L : ℕ)
    (agents : Fintype.card V ≤ L) (depth : t ≤ L)
    (nodes : ∀ a, nodeCount t (history G leader t a) ≤ L)
    (labels : ∀ a, Nat.size (maxLabel ell t (history G leader t a)) ≤ L) :
    ∃ orders : V → ℕ, ∃ counts : V → Counts,
      (∀ a, orders a ≠ Fintype.card V ∧
        Certificate ell (orders a) t (history G leader t a) (counts a)) ∧
      networkWitnessPayload G leader t orders counts ≤
        L * ((L + 1) * (2 * (L + 1) ^ 2 + 1)) := by
  obtain ⟨orders, counts, correct, _, _, payload⟩ :=
    network_complement_polynomial_witnesses G leader t ell valid no L depth nodes labels
  exact ⟨orders, counts, correct, payload.trans (Nat.mul_le_mul_right _ agents)⟩
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable TimingProtocolLocal
open scoped BigOperators
def vistaInput : Codec (Vista × Nat) := product vista natural
theorem vistaInput_length (v : Vista) (ell : Nat) :
    (vistaInput.encode (v, ell)).length = (vista.encode v).length + (2 * ell.size + 1) := by
  simp only [vistaInput, product, List.length_append, natural_length]
theorem levelNodes_length_card (v : Vista) (r : Nat) :
    (levelNodes v r).length = ((Finset.range v.nodes.size).filter (fun i => (v.node i).level = r)).card := by
  have equal : (levelNodes v r).toFinset =
      (Finset.range v.nodes.size).filter (fun i => (v.node i).level = r) := by
    ext i
    simp only [List.mem_toFinset, mem_levelNodes, Finset.mem_filter, Finset.mem_range]
  rw [← equal, List.toFinset_card_of_nodup (levelNodes_nodup v r)]
theorem decoded_nodeCount_le (v : Vista) (valid : v.valid = true) :
    Realizability.nodeCount (v.node v.bottom).level v.denotes ≤ v.nodes.size := by
  unfold Realizability.nodeCount
  simp_rw [← levelNodes_length_eq_visible_card v valid, levelNodes_length_card]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range _)
theorem nodeBits_le_vista (v : Vista) (i : Nat) (inside : i < v.nodes.size) :
    nodeBits (v.node i) ≤ (vista.encode v).length := by
  have member : v.node i ∈ v.nodes.toList := by
    apply List.mem_iff_getElem.mpr
    refine ⟨i, by simpa only [Array.length_toList] using inside, ?_⟩
    simp only [Array.getElem_toList inside, Vista.node, Array.getElem?_eq_getElem inside, Option.getD_some]
  have bound : nodeBits (v.node i) ≤ (v.nodes.toList.map nodeBits).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨v.node i, member, rfl⟩)
  rw [vista_length]
  omega
theorem degreeBits_le_node (n : Node) : n.degree.size ≤ nodeBits n := by
  unfold nodeBits
  omega
theorem redBits_le_node (n : Node) (source : Nat) : (countFrom n source).size ≤ nodeBits n := by
  unfold countFrom
  cases found : n.incoming.find? (fun edge => edge.1 == source) with
  | none => simp only [Option.map_none, Option.getD_none, Nat.size_zero]; exact Nat.zero_le _
  | some edge =>
      have member := List.mem_of_find?_eq_some found
      have bound : (2 * edge.1.size + 1) + (2 * edge.2.size + 1) ≤
          (n.incoming.map (fun edge => (2 * edge.1.size + 1) + (2 * edge.2.size + 1))).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨edge, member, rfl⟩)
      simp only [Option.map_some, Option.getD_some]
      unfold nodeBits
      omega
theorem decoded_degreeBits_le (v : Vista) (valid : v.valid = true) (r : Nat)
    (H : Counting.FullHistory (r + 1))
    (visible : H ∈ levels (v.node v.bottom).level v.denotes (r + 1)) :
    (degree r H).size ≤ (vista.encode v).length := by
  rw [← decodedLevel_eq_levels v valid] at visible
  obtain ⟨i, inside, _, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
  rw [degree_decode]
  exact (degreeBits_le_node _).trans (nodeBits_le_vista v i inside)
theorem decoded_redBits_le (v : Vista) (valid : v.valid = true) (r : Nat)
    (old : Counting.FullHistory r) (new : Counting.FullHistory (r + 1))
    (oldVisible : old ∈ levels (v.node v.bottom).level v.denotes r)
    (newVisible : new ∈ levels (v.node v.bottom).level v.denotes (r + 1)) :
    (red r old new).size ≤ (vista.encode v).length := by
  rw [← decodedLevel_eq_levels v valid] at oldVisible newVisible
  obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp oldVisible
  obtain ⟨j, jinside, jlevel, rfl⟩ := (mem_decodedLevel _ _ _).mp newVisible
  rw [red_decode v valid r i j inside jinside level jlevel]
  exact (redBits_le_node _ _).trans (nodeBits_le_vista v j jinside)
theorem decoded_maxLabel_bits_le (v : Vista) (valid : v.valid = true) (ell : Nat) :
    (Realizability.maxLabel ell (v.node v.bottom).level v.denotes).size ≤
      (vistaInput.encode (v, ell)).length := by
  let L := (vistaInput.encode (v, ell)).length
  have vistaBound : (vista.encode v).length ≤ L := by dsimp only [L]; rw [vistaInput_length]; omega
  have ellBound : ell.size ≤ L := by dsimp only [L]; rw [vistaInput_length]; omega
  apply Nat.size_le.mpr
  unfold Realizability.maxLabel
  apply max_lt_iff.mpr
  refine ⟨Nat.size_le.mp ellBound, max_lt_iff.mpr ⟨?_, ?_⟩⟩
  · unfold Realizability.maxRed
    apply (Finset.sup_lt_iff (by positivity)).mpr
    intro r _
    apply (Finset.sup_lt_iff (by positivity)).mpr
    intro old oldVisible
    apply (Finset.sup_lt_iff (by positivity)).mpr
    intro new newVisible
    exact Nat.size_le.mp ((decoded_redBits_le v valid r old new oldVisible newVisible).trans vistaBound)
  · unfold Realizability.maxDegree
    apply (Finset.sup_lt_iff (by positivity)).mpr
    intro r _
    apply (Finset.sup_lt_iff (by positivity)).mpr
    intro H visible
    exact Nat.size_le.mp ((decoded_degreeBits_le v valid r H visible).trans vistaBound)
theorem vistaInput_parameters (v : Vista) (valid : v.valid = true) (ell : Nat) :
    (v.node v.bottom).level ≤ (vistaInput.encode (v, ell)).length ∧
    Realizability.nodeCount (v.node v.bottom).level v.denotes ≤ (vistaInput.encode (v, ell)).length ∧
    (Realizability.maxLabel ell (v.node v.bottom).level v.denotes).size ≤
      (vistaInput.encode (v, ell)).length := by
  have nodes : v.nodes.size ≤ (vistaInput.encode (v, ell)).length := by
    rw [vistaInput_length]
    exact (vista_nodes_le_length v).trans (Nat.le_add_right _ _)
  exact ⟨(RealizabilityVerifier.valid_depth_lt_size v valid).le.trans nodes,
    (decoded_nodeCount_le v valid).trans nodes, decoded_maxLabel_bits_le v valid ell⟩
theorem supportBound_bits_encoded (v : Vista) (valid : v.valid = true) (ell : Nat) :
    (Realizability.supportBound ell (v.node v.bottom).level v.denotes).size ≤
      2 * ((vistaInput.encode (v, ell)).length + 1) ^ 2 + 1 := by
  obtain ⟨depth, nodes, labels⟩ := vistaInput_parameters v valid ell
  exact SupportBitLength.support_power_size_polynomial _ _ _ _ depth nodes labels
theorem compatible_threshold_bits_encoded (v : Vista) (valid : v.valid = true) (ell : Nat) :
    (Realizability.supportBound ell (v.node v.bottom).level v.denotes + ell + 2).size ≤
      2 * ((vistaInput.encode (v, ell)).length + 1) ^ 2 + 1 := by
  obtain ⟨depth, nodes, labels⟩ := vistaInput_parameters v valid ell
  apply SupportBitLength.compatible_order_size_polynomial_of_leaders_le_max _ _ _ _ _
    depth nodes labels
  exact Nat.le_max_left _ _
end Counting.Encoding
end
section
namespace Counting.StackMachine.FieldAccess
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def readField (extra : Nat) (w : Fin 5 ↪ Fin (extra+5)) : Routine (extra+3) :=
  sequence (forEach (w 1) (ofProgram (skipProgram (extra+3) (w 0))))
    (ofProgram (flaggedProgram (extra+1) (w 0) (w 2) (w 3) (w 4)))
def seekStore (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  Function.update (Function.update store (w 1) []) (w 0)
    (skipMany (store (w 1)).length (store (w 0)))
def readResult (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : Fin (extra+5) → List Bool :=
  flaggedResult (extra+1) (w 0) (w 2) (w 3) (w 4) (seekStore extra w store)
theorem readField_executes (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) (empty : store (w 3)=[]) :
    ∃ time ≤ 4*(store (w 0)).length+3*(store (w 1)).length+6,
      Executes (readField extra w) store time (readResult extra w store) := by
  have distinct (i j : Fin 5) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
  have sought := seek_executes (extra+3) (w 0) (w 1) (distinct 0 1 (by decide)) store
  change Executes (forEach (w 1) (ofProgram (skipProgram (extra+3) (w 0)))) store
    (scanCost (store (w 1)).length (store (w 0))) (seekStore extra w store) at sought
  obtain ⟨time,bound,read⟩ := flagged_executes (extra+1) (w 0) (w 2) (w 3) (w 4)
    (distinct 0 2 (by decide)) (distinct 0 3 (by decide)) (distinct 2 3 (by decide))
    (distinct 4 0 (by decide)) (distinct 4 2 (by decide)) (distinct 4 3 (by decide))
    (seekStore extra w store) (by simp [seekStore,w.injective.eq_iff,empty])
  refine ⟨_,?_,sought.sequence read⟩
  have scan := scanCost_le (store (w 1)).length (store (w 0))
  have suffix := skipMany_length (store (w 1)).length (store (w 0))
  simp only [seekStore,Function.update_self] at bound
  omega
theorem readResult_payload (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) :
    readResult extra w store (w 2)=
      (selectPayload (store (w 0)) (store (w 1)).length).getD []++store (w 2) := by
  unfold readResult flaggedResult
  simp only [seekStore,Function.update_self]
  cases parsed : Encoding.unframe (skipMany (store (w 1)).length (store (w 0))) with
  | none => simp [selectPayload,parsed,parserStore,w.injective.eq_iff]
  | some pair =>
      obtain ⟨payload,suffix⟩:=pair
      simp [selectPayload,parsed,parserStore,w.injective.eq_iff]
theorem readResult_status (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) :
    readResult extra w store (w 4)=
      (selectPayload (store (w 0)) (store (w 1)).length).isSome::store (w 4) := by
  rw [readResult,flagged_result_flag]
  simp [seekStore,w.injective.eq_iff,selectPayload]
theorem readResult_source_length (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) :
    (readResult extra w store (w 0)).length ≤ (store (w 0)).length := by
  unfold readResult flaggedResult
  simp only [seekStore,Function.update_self]
  cases parsed : Encoding.unframe (skipMany (store (w 1)).length (store (w 0))) with
  | none => simp [parserStore,w.injective.eq_iff]
  | some pair =>
      obtain ⟨payload,suffix⟩:=pair
      have split := Machine.unframe_sound _ _ _ parsed
      have bound := skipMany_length (store (w 1)).length (store (w 0))
      rw [split,List.length_append] at bound
      simp only [Function.update_of_ne (fun eq => (by decide : (0:Fin 5)≠4) (w.injective eq)),parserStore,ite_true]
      omega
theorem readResult_scratch (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : readResult extra w store (w 3)=[] := by
  apply flagged_result_scratch
  all_goals intro eq; have := w.injective eq; contradiction
theorem readResult_counter (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) : readResult extra w store (w 1)=[] := by
  unfold readResult flaggedResult
  cases Encoding.unframe (seekStore extra w store (w 0)) with
  | none => simp [parserStore,seekStore,w.injective.eq_iff]
  | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,seekStore,w.injective.eq_iff]
theorem readResult_other (extra : Nat) (w : Fin 5 ↪ Fin (extra+5))
    (store : Fin (extra+5) → List Bool) (r : Fin (extra+5))
    (outside : ∀ i : Fin 5,r≠w i) : readResult extra w store r=store r := by
  unfold readResult flaggedResult
  cases Encoding.unframe (seekStore extra w store (w 0)) with
  | none => simp [parserStore,seekStore,outside]
  | some pair => obtain ⟨payload,suffix⟩:=pair; simp [parserStore,seekStore,outside]
end Counting.StackMachine.FieldAccess
end
section
namespace Counting.StackMachine.FieldAccess
open Routine
set_option backward.isDefEq.respectTransparency false
variable {extra : Nat}
def readerRoles (w : Fin 8 ↪ Fin (extra+8)) : Fin 5 ↪ Fin (extra+8) where
  toFun i := w (![4,5,2,6,3] i)
  inj' := fun _ _ h => (by decide : Function.Injective (fun i : Fin 5 => (![4,5,2,6,3] i : Fin 8)))
    (w.injective h)
def preservingRead (extra : Nat) (w : Fin 8 ↪ Fin (extra+8)) : Routine (extra+6) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+5) (w 0) (w 4) (w 7)))
    (sequence (ofProgram (ListPrograms.copyProgram (extra+5) (w 1) (w 5) (w 7)))
      (sequence (readField (extra+3) (readerRoles w)) (clear (w 4))))
theorem preservingRead_executes (extra : Nat) (w : Fin 8 ↪ Fin (extra+8))
    (store : Fin (extra+8) → List Bool)
    (e4 : store (w 4)=[]) (e5 : store (w 5)=[]) (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) :
    ∃ time ≤ 10*(store (w 0)).length+8*(store (w 1)).length+14,
      Executes (preservingRead extra w) store time
        (Function.update (Function.update store (w 2)
          ((selectPayload (store (w 0)) (store (w 1)).length).getD []++store (w 2)))
          (w 3) ((selectPayload (store (w 0)) (store (w 1)).length).isSome::store (w 3))) := by
  have distinct (i j : Fin 8) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
  let first := Function.update store (w 4) (store (w 0))
  let second := Function.update first (w 5) (store (w 1))
  have firstAt (i : Fin 8) (h : i≠4) : first (w i)=store (w i) := by
    simp [first,distinct i 4 h]
  have secondAt (i : Fin 8) (h4 : i≠4) (h5 : i≠5) : second (w i)=store (w i) := by
    simp [second,distinct i 5 h5,firstAt i h4]
  have firstCopy : Executes (ofProgram (ListPrograms.copyProgram (extra+5) (w 0) (w 4) (w 7)))
      store (5*(store (w 0)).length+2) first := by
    simpa +instances only [ListPrograms.copyProgram,first,e4,List.append_nil] using
      copy_executes (extra+5) (w 0) (w 4) (w 7) (distinct 0 4 (by decide))
        (distinct 0 7 (by decide)) (distinct 4 7 (by decide)) store e7
  have secondCopy : Executes (ofProgram (ListPrograms.copyProgram (extra+5) (w 1) (w 5) (w 7)))
      first (5*(store (w 1)).length+2) second := by
    have run := copy_executes (extra+5) (w 1) (w 5) (w 7) (distinct 1 5 (by decide))
      (distinct 1 7 (by decide)) (distinct 5 7 (by decide)) first (by rw [firstAt 7 (by decide),e7])
    simpa +instances only [ListPrograms.copyProgram,firstAt 1 (by decide),firstAt 5 (by decide),e5,
      List.append_nil,second] using run
  let result := readResult (extra+3) (readerRoles w) second
  have readerInput : second (readerRoles w 0)=store (w 0) := by simp [readerRoles,second,first,w.injective.eq_iff]
  have readerIndex : second (readerRoles w 1)=store (w 1) := by simp [readerRoles,second]
  have readerOutput : second (readerRoles w 2)=store (w 2) := by exact secondAt 2 (by decide) (by decide)
  have readerFlag : second (readerRoles w 4)=store (w 3) := by exact secondAt 3 (by decide) (by decide)
  have readerWork : second (readerRoles w 3)=[] := by rw [show readerRoles w 3=w 6 from rfl,secondAt 6 (by decide) (by decide),e6]
  obtain ⟨readTime,readBound,readRun⟩ := readField_executes (extra+3) (readerRoles w) second readerWork
  rw [readerInput,readerIndex] at readBound
  have sourceBound := readResult_source_length (extra+3) (readerRoles w) second
  rw [readerInput] at sourceBound
  change (result (w 4)).length ≤ (store (w 0)).length at sourceBound
  have payload := readResult_payload (extra+3) (readerRoles w) second
  rw [readerInput,readerIndex,readerOutput] at payload
  have flag := readResult_status (extra+3) (readerRoles w) second
  rw [readerInput,readerIndex,readerFlag] at flag
  have counter := readResult_counter (extra+3) (readerRoles w) second
  have scratch := readResult_scratch (extra+3) (readerRoles w) second
  change result (w 2)=_ at payload
  change result (w 3)=_ at flag
  change result (w 5)=[] at counter
  change result (w 6)=[] at scratch
  have cleared := clear_executes (registers := extra+6) (w 4) result
  have restored : Function.update result (w 4) [] =
      Function.update (Function.update store (w 2)
        ((selectPayload (store (w 0)) (store (w 1)).length).getD []++store (w 2)))
        (w 3) ((selectPayload (store (w 0)) (store (w 1)).length).isSome::store (w 3)) := by
    funext r
    by_cases a : r=w 4
    · subst r; simp [e4,w.injective.eq_iff]
    · by_cases b : r=w 2
      · subst r; simp [payload,w.injective.eq_iff]
      · by_cases c : r=w 3
        · subst r; simp [flag,w.injective.eq_iff]
        · by_cases d : r=w 5
          · subst r; simp [counter,e5,w.injective.eq_iff]
          · by_cases e : r=w 6
            · subst r; simp [scratch,e6,w.injective.eq_iff]
            · have unchanged := readResult_other (extra+3) (readerRoles w) second r (by
                intro i
                fin_cases i <;> assumption)
              change result r=second r at unchanged
              simp [a,b,c,d,unchanged,second,first]
  rw [restored] at cleared
  refine ⟨_,?_,firstCopy.sequence (secondCopy.sequence (readRun.sequence cleared))⟩
  omega
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
theorem skipMany_framed {α : Type} (codec : Encoding.Codec α)
    (count : Nat) (values : List α) :
    skipMany count (Encoding.sequence (Encoding.framed codec) values)=
      Encoding.sequence (Encoding.framed codec) (values.drop count) := by
  induction count generalizing values with
  | zero => rfl
  | succ count ih =>
      cases values with
      | nil => simp [Encoding.sequence]
      | cons value values =>
          simp only [skipMany,Encoding.sequence,Encoding.framed,skipRest_frame,List.drop_succ_cons]
          exact ih values
theorem selectPayload_framed {α : Type} (codec : Encoding.Codec α)
    (values : List α) (index : Nat) :
    selectPayload (Encoding.sequence (Encoding.framed codec) values) index=
      (values[index]?).map codec.encode := by
  rw [selectPayload,skipMany_framed,←List.head?_drop]
  cases values.drop index with
  | nil => rfl
  | cons value values => simp [Encoding.sequence,Encoding.framed,Encoding.unframe_frame]
theorem selectPayload_framedList {α : Type} (codec : Encoding.Codec α)
    (values : List α) (index : Nat) :
    selectPayload ((Encoding.list (Encoding.framed codec)).encode values) (index+1)=
      (values[index]?).map codec.encode := by
  change (Encoding.unframe (skipMany index (skipRest
    (Encoding.frame values.length.bits++Encoding.sequence (Encoding.framed codec) values)))).map (·.1)=_
  rw [skipRest_frame]
  exact selectPayload_framed codec values index
theorem replaceFieldWord_framed {α : Type} (codec : Encoding.Codec α)
    (values : List α) (index : Nat) (replacement : α) (valid : index<values.length) :
    replaceFieldWord (Encoding.sequence (Encoding.framed codec) values) index
      (Encoding.frame (codec.encode replacement))=
      Encoding.sequence (Encoding.framed codec) (values.set index replacement) := by
  induction index generalizing values with
  | zero =>
      cases values with
      | nil => simp at valid
      | cons value values =>
          simp [replaceFieldWord,frontMany,skipMany,Encoding.sequence,Encoding.framed,skipRest_frame]
  | succ index ih =>
      cases values with
      | nil => simp at valid
      | cons value values =>
          have inside : index<values.length := by simpa using valid
          have tail := ih values inside
          simp only [replaceFieldWord,frontMany,skipMany,Encoding.sequence,Encoding.framed,
            frameFront_frame,skipRest_frame,List.set_cons_succ,List.append_assoc] at tail ⊢
          rw [tail]
theorem replaceFieldWord_framedList {α : Type} (codec : Encoding.Codec α)
    (values : List α) (index : Nat) (replacement : α) (valid : index<values.length) :
    replaceFieldWord ((Encoding.list (Encoding.framed codec)).encode values) (index+1)
      (Encoding.frame (codec.encode replacement))=
      (Encoding.list (Encoding.framed codec)).encode (values.set index replacement) := by
  change frontMany (index+1) (Encoding.frame values.length.bits++Encoding.sequence (Encoding.framed codec) values)++
    Encoding.frame (codec.encode replacement)++skipRest (skipMany (index+1)
      (Encoding.frame values.length.bits++Encoding.sequence (Encoding.framed codec) values))=_
  rw [frontMany,frameFront_frame,skipRest_frame,skipMany,skipRest_frame]
  simp only [List.append_assoc]
  have replaced := replaceFieldWord_framed codec values index replacement valid
  simp only [replaceFieldWord,List.append_assoc] at replaced
  rw [replaced]
  simp only [Encoding.list,List.length_set,Encoding.natural]
theorem preservingRead_framedList_executes {α : Type} (codec : Encoding.Codec α)
    (extra : Nat) (w : Fin 8 ↪ Fin (extra+8)) (store : Fin (extra+8) → List Bool)
    (values : List α) (index : Nat)
    (source : store (w 0)=(Encoding.list (Encoding.framed codec)).encode values)
    (counter : store (w 1)=List.replicate (index+1) true)
    (e4 : store (w 4)=[]) (e5 : store (w 5)=[]) (e6 : store (w 6)=[]) (e7 : store (w 7)=[]) :
    ∃ time ≤ 10*((Encoding.list (Encoding.framed codec)).encode values).length+8*(index+1)+14,
      Routine.Executes (preservingRead extra w) store time
        (Function.update (Function.update store (w 2)
          (((values[index]?).map codec.encode).getD []++store (w 2)))
          (w 3) ((values[index]?).isSome::store (w 3))) := by
  simpa only [source,counter,List.length_replicate,selectPayload_framedList,Option.isSome_map] using
    preservingRead_executes extra w store e4 e5 e6 e7
theorem replace_framedList_executes {α : Type} (codec : Encoding.Codec α)
    (extra : Nat) (w : Fin 5 ↪ Fin (extra+5)) (store : Fin (extra+5) → List Bool)
    (values : List α) (index : Nat) (replacement : α) (valid : index<values.length)
    (source : store (w 0)=(Encoding.list (Encoding.framed codec)).encode values)
    (counter : store (w 1)=List.replicate (index+1) true)
    (field : store (w 2)=Encoding.frame (codec.encode replacement))
    (e3 : store (w 3)=[]) (e4 : store (w 4)=[]) :
    ∃ time ≤ 5*((Encoding.list (Encoding.framed codec)).encode values).length+
        3*(index+1)+5*(Encoding.frame (codec.encode replacement)).length+8,
      Routine.Executes (replaceRoutine extra w) store time
        (Function.update (Function.update store (w 1) []) (w 0)
          ((Encoding.list (Encoding.framed codec)).encode (values.set index replacement))) := by
  refine ⟨replaceCost ((Encoding.list (Encoding.framed codec)).encode values)
    (List.replicate (index+1) true) (Encoding.frame (codec.encode replacement)),?_,?_⟩
  · simpa only [source,counter,field,List.length_replicate] using
      replaceCost_le (store (w 0)) (store (w 1)) (store (w 2))
  · simpa only [source,counter,field,List.length_replicate,
      replaceFieldWord_framedList codec values index replacement valid] using
      replace_executes extra w store e3 e4
end Counting.StackMachine.FieldAccess
end
section
namespace Counting.StackMachine.FieldAccess
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
variable {extra : Nat}
def writeRoles (w : Fin 6 ↪ Fin (extra+6)) : Fin 5 ↪ Fin (extra+6) where
  toFun i := w (![0,1,5,3,4] i)
  inj' := fun _ _ h => (by decide : Function.Injective (fun i : Fin 5 => (![0,1,5,3,4] i : Fin 6)))
    (w.injective h)
def writePayload (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) : Routine (extra+4) :=
  sequence (frameRoutine (extra+3) (w 2) (w 5) (w 4))
    (sequence (replaceRoutine (extra+1) (writeRoles w)) (clear (w 5)))
def writePayloadResult (w : Fin 6 ↪ Fin (extra+6)) (store : Fin (extra+6) → List Bool) :
    Fin (extra+6) → List Bool :=
  Function.update (Function.update (Function.update store (w 1) []) (w 2) []) (w 0)
    (replaceFieldWord (store (w 0)) (store (w 1)).length (Encoding.frame (store (w 2))))
theorem writePayload_executes (extra : Nat) (w : Fin 6 ↪ Fin (extra+6))
    (store : Fin (extra+6) → List Bool)
    (e3 : store (w 3)=[]) (e4 : store (w 4)=[]) (e5 : store (w 5)=[]) :
    ∃ time ≤ 5*(store (w 0)).length+3*(store (w 1)).length+17*(store (w 2)).length+21,
      Executes (writePayload extra w) store time (writePayloadResult w store) := by
  have distinct (i j : Fin 6) (h : i≠j) : w i≠w j := fun eq => h (w.injective eq)
  let framed := Function.update (Function.update store (w 2) []) (w 5) (Encoding.frame (store (w 2)))
  have framing : Executes (frameRoutine (extra+3) (w 2) (w 5) (w 4)) store
      (5*(store (w 2)).length+4) framed := by
    simpa only [e5,List.append_nil,framed] using frame_executes_updates (extra+3) (w 2) (w 5) (w 4)
      (distinct 2 5 (by decide)) (distinct 2 4 (by decide)) (distinct 5 4 (by decide)) store e4
  have atOther (i : Fin 6) (h2 : i≠2) (h5 : i≠5) : framed (w i)=store (w i) := by
    simp [framed,distinct i 2 h2,distinct i 5 h5]
  have atField : framed (writeRoles w 2)=Encoding.frame (store (w 2)) := by simp [writeRoles,framed]
  have atSource : framed (writeRoles w 0)=store (w 0) := atOther 0 (by decide) (by decide)
  have atIndex : framed (writeRoles w 1)=store (w 1) := atOther 1 (by decide) (by decide)
  let replaced := Function.update (Function.update framed (w 1) []) (w 0)
    (replaceFieldWord (store (w 0)) (store (w 1)).length (Encoding.frame (store (w 2))))
  have replacing : Executes (replaceRoutine (extra+1) (writeRoles w)) framed
      (replaceCost (store (w 0)) (store (w 1)) (Encoding.frame (store (w 2)))) replaced := by
    simpa only [atSource,atIndex,atField,atOther 0 (by decide) (by decide),atOther 1 (by decide) (by decide),show writeRoles w 0=w 0 from rfl,
      show writeRoles w 1=w 1 from rfl,replaced] using
      replace_executes (extra+1) (writeRoles w) framed
        (by change framed (w 3)=[]; rw [atOther 3 (by decide) (by decide),e3])
        (by change framed (w 4)=[]; rw [atOther 4 (by decide) (by decide),e4])
  have atFramed : replaced (w 5)=Encoding.frame (store (w 2)) := by
    simp [replaced,framed,w.injective.eq_iff]
  have cleaning := clear_executes (registers := extra+4) (w 5) replaced
  rw [atFramed] at cleaning
  have final : Function.update replaced (w 5) []=writePayloadResult w store := by
    funext r
    by_cases h0 : r=w 0
    · subst r; simp [replaced,writePayloadResult,w.injective.eq_iff]
    · by_cases h1 : r=w 1
      · subst r; simp [replaced,writePayloadResult,w.injective.eq_iff]
      · by_cases h2 : r=w 2
        · subst r; simp [replaced,framed,writePayloadResult,w.injective.eq_iff]
        · by_cases h5 : r=w 5
          · subst r; simp [writePayloadResult,w.injective.eq_iff,e5]
          · simp [replaced,framed,writePayloadResult,h0,h1,h2,h5]
  rw [final] at cleaning
  refine ⟨_,?_,framing.sequence (replacing.sequence cleaning)⟩
  have bounded := replaceCost_le (store (w 0)) (store (w 1)) (Encoding.frame (store (w 2)))
  rw [Encoding.frame_length] at bounded ⊢
  omega
theorem writePayload_framedList_executes {α : Type} (codec : Encoding.Codec α)
    (extra : Nat) (w : Fin 6 ↪ Fin (extra+6)) (store : Fin (extra+6) → List Bool)
    (values : List α) (index : Nat) (replacement : α) (valid : index<values.length)
    (source : store (w 0)=(Encoding.list (Encoding.framed codec)).encode values)
    (counter : store (w 1)=List.replicate (index+1) true)
    (payload : store (w 2)=codec.encode replacement)
    (e3 : store (w 3)=[]) (e4 : store (w 4)=[]) (e5 : store (w 5)=[]) :
    ∃ time ≤ 5*((Encoding.list (Encoding.framed codec)).encode values).length+
        3*(index+1)+17*(codec.encode replacement).length+21,
      Executes (writePayload extra w) store time
        (Function.update (Function.update (Function.update store (w 1) []) (w 2) []) (w 0)
          ((Encoding.list (Encoding.framed codec)).encode (values.set index replacement))) := by
  simpa only [writePayloadResult,source,counter,payload,List.length_replicate,
    replaceFieldWord_framedList codec values index replacement valid] using
    writePayload_executes extra w store e3 e4 e5
end Counting.StackMachine.FieldAccess
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NaturalCall
open Routine
def paddedAddresses : Fin 7 ↪ Fin 10 := ⟨fun index => ⟨index.val,by omega⟩,
  by intro a b equal; exact Fin.ext (congrArg (fun index : Fin 10 => index.val) equal)⟩
abbrev paddedMultiply : Routine 8 := relocate Binary.multiplicationRoutine paddedAddresses
abbrev multiplicationRoutine : Routine 11 := callNatural paddedMultiply
theorem multiplication_executes (first second : List Bool) :
    ∃ time ≤ 82000*(first.length+second.length+1)^3,
      Executes multiplicationRoutine (file first second [] [] [] [] []) time
        (file first second (Encoding.value first*Encoding.value second).bits [] [] [] []) := by
  have computes := relocate_computes Binary.multiplicationRoutine paddedAddresses rfl rfl
    Binary.productFunction (Complexity.polynomial 100 3) Binary.multiplication_computes
  obtain ⟨time,bounded,ran⟩ := call_executes paddedMultiply Binary.productFunction
    (Complexity.polynomial 100 3) computes (· * ·) Binary.productFunction_natural first second
  refine ⟨time,bounded.trans ?_,ran⟩
  have encoded := arguments_length first second
  have power := Nat.pow_le_pow_left
    (show (arguments first second).length+1 ≤ 3*(first.length+second.length+1) by omega) 3
  have linear : first.length+second.length+1 ≤ (first.length+second.length+1)^3 := by
    have square := Nat.one_le_pow' 2 (first.length+second.length)
    have product := Nat.mul_le_mul_left (first.length+second.length+1) square
    nlinarith
  change 30*(100*((arguments first second).length+1)^3+(arguments first second).length+first.length+second.length+10) ≤ _
  nlinarith
theorem product_bits_length (first second : List Bool) :
    (Encoding.value first*Encoding.value second).bits.length ≤ first.length+second.length := by
  rw [Encoding.bits_length_le_iff,pow_add]
  have a := Binary.value_lt_pow_length first
  have b := Binary.value_lt_pow_length second
  have product := Nat.mul_le_mul
    (show Encoding.value first+1 ≤ 2^first.length by omega)
    (show Encoding.value second+1 ≤ 2^second.length by omega)
  nlinarith
end Counting.StackMachine.NaturalCall
end
section
namespace Counting.StackMachine.Binary
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev PredWorkspace (extra : Nat) := Fin 8 ↪ Fin (extra+8)
def positivePredecessor (extra : Nat) (w : PredWorkspace extra) : Routine (extra+6) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+5) (w 0) (w 2) (w 6)))
    (sequence (pushBit (w 3) true)
      (sequence (ofProgram (subtractProgram (extra+5) (w 2) (w 3) (w 4)))
        (sequence (ofProgram (ListPrograms.reverseProgram (extra+6) (w 4) (w 1)))
          (normalizePayload (extra+5) (w 1) (w 5) (w 6)))))
theorem positivePredecessor_executes (extra : Nat) (w : PredWorkspace extra)
    (store : Fin (extra+8)→List Bool) (n : Nat) (positive : 0<n)
    (source : store (w 0)=n.bits)
    (empty : ∀ i∈([1,2,3,4,5,6] : List (Fin 8)),store (w i)=[]) :
    ∃ time ≤ 50*(n.size+1),
      Executes (positivePredecessor extra w) store time (Function.update store (w 1) (n-1).bits) := by
  have copying := copy_executes (extra+5) (w 0) (w 2) (w 6)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff])
    (by simp [w.injective.eq_iff]) store (empty 6 (by simp))
  let copied := Function.update store (w 2) n.bits
  have copyAs : Executes (ofProgram (ListPrograms.copyProgram (extra+5) (w 0) (w 2) (w 6)))
      store (5*n.bits.length+2) copied := by
    simpa +instances [copied,source,empty] using copying
  have pushing := pushBit_executes (w 3) true copied
  let ready := Function.update copied (w 3) [true]
  have pushAs : Executes (pushBit (w 3) true) copied 1 ready := by
    simpa [ready,copied,w.injective.eq_iff,empty] using pushing
  have subtracting := binary_subtract_executes (extra+5) (w 2) (w 3) (w 4)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff])
    (by simp [w.injective.eq_iff]) ready
  let digits := (subtractBits false n.bits [true]).1
  let reversed := Function.update store (w 4) digits.reverse
  have subAs : Executes (ofProgram (subtractProgram (extra+5) (w 2) (w 3) (w 4)))
      ready (3*max n.bits.length 1+2) reversed := by
    have s2 : ready (w 2)=n.bits := by simp [ready,copied,w.injective.eq_iff]
    have s3 : ready (w 3)=[true] := by simp [ready]
    rw [s2,s3] at subtracting
    simp only [List.length_cons,List.length_nil] at subtracting
    convert subtracting using 1
    funext r
    by_cases e2 : r=w 2
    · subst r;simp [reversed,w.injective.eq_iff,empty]
    · by_cases e3 : r=w 3
      · subst r;simp [reversed,w.injective.eq_iff,empty]
      · simp [reversed,ready,copied,digits,e2,e3,Function.update_apply,w.injective.eq_iff,empty]
  have reversing := reverse_executes (extra+6) (w 4) (w 1)
    (by simp [w.injective.eq_iff]) reversed
  let forward := Function.update store (w 1) digits
  have revAs : Executes (ofProgram (ListPrograms.reverseProgram (extra+6) (w 4) (w 1)))
      reversed (2*digits.length+1) forward := by
    have contents : reversed (w 4)=digits.reverse := by simp [reversed]
    rw [contents,List.length_reverse,List.reverse_reverse] at reversing
    convert reversing using 1
    funext r
    by_cases e4 : r=w 4
    · subst r;simp [forward,w.injective.eq_iff,empty]
    · simp [forward,reversed,e4,Function.update_apply,w.injective.eq_iff,empty]
  have normalizing := normalizePayload_executes (extra+5) (w 1) (w 5) (w 6)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff])
    (by simp [w.injective.eq_iff]) forward
    (by simp [forward,w.injective.eq_iff,empty]) (by simp [forward,w.injective.eq_iff,empty])
  have value : Encoding.value digits=n-1 := by
    have one : Encoding.value [true]=1 := by decide
    have result := subtractBits_of_le false n.bits [true] (by simp [one,Encoding.value_bits];omega)
    simpa only [one,Encoding.value_bits,Bool.false_eq_true,ite_false,Nat.add_zero] using result
  have normAs : Executes (normalizePayload (extra+5) (w 1) (w 5) (w 6)) forward
      (normalizePayloadCost digits) (Function.update store (w 1) (n-1).bits) := by
    simpa only [forward,Function.update_self,Function.update_idem,value] using normalizing
  have execution := copyAs.sequence (pushAs.sequence (subAs.sequence (revAs.sequence normAs)))
  refine ⟨_,?_,execution⟩
  have length : digits.length=max n.bits.length 1 := subtractBits_length false n.bits [true]
  have normBound := normalizePayloadCost_le digits
  rw [length,Encoding.bits_length] at normBound
  rw [length,Encoding.bits_length]
  omega
end Counting.StackMachine.Binary
end
section
namespace Counting.StackMachine.Binary
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def predecessor (extra : Nat) (w : PredWorkspace extra) : Routine (extra+6) :=
  sequence (DagValidation.emptyFlag (w 0) (w 7))
    (branchRoutine (w 7) (skip (extra+6)) (positivePredecessor extra w))
theorem predecessor_executes (extra : Nat) (w : PredWorkspace extra)
    (store : Fin (extra+8)→List Bool) (n : Nat)
    (source : store (w 0)=n.bits)
    (empty : ∀ i∈([1,2,3,4,5,6,7] : List (Fin 8)),store (w i)=[]) :
    ∃ time ≤ 60*(n.size+1),
      Executes (predecessor extra w) store time (Function.update store (w 1) (n-1).bits) := by
  have nil_iff : n.bits=[] ↔ n=0 := by
    constructor
    · intro equal
      have values := congrArg Encoding.value equal
      simpa only [Encoding.value_bits,Encoding.value] using values
    · rintro rfl;rfl
  have flagging := DagValidation.emptyFlag_executes (w 0) (w 7) store
  let checked := Function.update store (w 7) [decide (n=0)]
  have flagAs : Executes (DagValidation.emptyFlag (w 0) (w 7)) store
      (DagValidation.emptyFlagCost n.bits) checked := by
    simpa only [source,empty 7 (by simp),nil_iff,checked] using flagging
  have popped : Function.update checked (w 7) []=store := by
    simp only [checked,Function.update_idem,←empty 7 (by simp),Function.update_eq_self]
  have flagBound : DagValidation.emptyFlagCost n.bits ≤ 3 := by
    unfold DagValidation.emptyFlagCost
    split <;> omega
  by_cases zero : n=0
  · have branching := branch_executes_true (w 7) (skip (extra+6)) (positivePredecessor extra w)
      checked store [] 0 (by simp [checked,zero])
      (by rw [popped];exact skip_executes store)
    have result : Function.update store (w 1) (n-1).bits=store := by
      rw [zero]
      change Function.update store (w 1) []=store
      rw [←empty 1 (by simp),Function.update_eq_self]
    rw [result]
    exact ⟨_,by omega,flagAs.sequence branching⟩
  · obtain ⟨time,bound,executing⟩ := positivePredecessor_executes extra w store n (by omega) source
      (by intro i member;exact empty i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢;tauto))
    have branching := branch_executes_false (w 7) (skip (extra+6)) (positivePredecessor extra w)
      checked (Function.update store (w 1) (n-1).bits) [] time (by simp [checked,zero])
      (by rw [popped];exact executing)
    exact ⟨_,by omega,flagAs.sequence branching⟩
end Counting.StackMachine.Binary
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
open EncodingPrograms
def branchRead {registers : Nat} (flag : Fin (registers+2)) (yes no : Routine registers) : Routine registers :=
  branchRoutine flag (sequence (pushBit flag true) yes) (sequence (pushBit flag false) no)
theorem branchRead_executes {registers : Nat} (flag : Fin (registers+2)) (yes no : Routine registers)
    (bit : Bool) (tail : List Bool) (store result : Store registers) (time : Nat)
    (condition : store flag=bit::tail)
    (executed : Executes (if bit then yes else no) store time result) :
    Executes (branchRead flag yes no) store (time+3) result := by
  have restored := pushBit_executes flag bit (Function.update store flag tail)
  have equal : Function.update (Function.update store flag tail) flag
      (bit::Function.update store flag tail flag)=store := by
    rw [Function.update_self,Function.update_idem,← condition,Function.update_eq_self]
  rw [equal] at restored
  cases bit
  · have combined := restored.sequence executed
    have run := branch_executes_false flag (sequence (pushBit flag true) yes) (sequence (pushBit flag false) no)
      store result tail (1+1+time) condition combined
    simpa only [branchRead,show 1+(1+1+time)=time+3 by omega] using run
  · have combined := restored.sequence executed
    have run := branch_executes_true flag (sequence (pushBit flag true) yes) (sequence (pushBit flag false) no)
      store result tail (1+1+time) condition combined
    simpa only [branchRead,show 1+(1+1+time)=time+3 by omega] using run
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Lookup
def dropProgram (extra : Nat) (source counter : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 2
  code control := match control.val with
    | 0 => .pop counter 2 1 1
    | 1 => .pop source 0 0 0
    | _ => .halt
def dropConfig (extra : Nat) (source counter : Fin (extra+2))
    (control : Control (dropProgram extra source counter))
    (base : Fin (extra+2) → List Bool) (input count : List Bool) :
    Config (dropProgram extra source counter) :=
  ⟨control,fun r => if r=source then input else if r=counter then count else base r⟩
theorem drop_two (extra : Nat) (source counter : Fin (extra+2)) (distinct : source ≠ counter)
    (base : Fin (extra+2) → List Bool) (input count : List Bool) (token : Bool) :
    Machine.run (step (dropProgram extra source counter)) 2
      (dropConfig extra source counter 0 base input (token::count)) =
      some (dropConfig extra source counter 0 base input.tail count) := by
  cases token <;> cases input <;> simp [Machine.run,step,dropProgram,dropConfig,Ne.symm distinct,distinct]
  all_goals
    try refine ⟨rfl, ?_⟩
    try funext r
    try by_cases a : r=source
    · subst r; simp [distinct]
    · by_cases b : r=counter
      · subst r; simp [Ne.symm distinct]
      · simp [a,b]
theorem drop_run (extra : Nat) (source counter : Fin (extra+2)) (distinct : source ≠ counter)
    (base : Fin (extra+2) → List Bool) (input count : List Bool) :
    Machine.run (step (dropProgram extra source counter)) (2*count.length+1)
      (dropConfig extra source counter 0 base input count) =
      some (dropConfig extra source counter 2 base (input.drop count.length) []) := by
  induction count generalizing input with
  | nil => simp [Machine.run,step,dropProgram,dropConfig,Ne.symm distinct] <;> try rfl
  | cons bit count ih =>
      rw [List.length_cons,show 2*(count.length+1)+1=2+(2*count.length+1) by omega,
        Machine.run_add,drop_two extra source counter distinct,Option.bind_some,ih]
      congr 2
      cases input <;> simp
theorem drop_executes (extra : Nat) (source counter : Fin (extra+2)) (distinct : source ≠ counter)
    (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (dropProgram extra source counter)) store
      (2*(store counter).length+1)
      (Function.update (Function.update store counter []) source ((store source).drop (store counter).length)) := by
  have start : dropConfig extra source counter 0 store (store source) (store counter) =
      (⟨0,store⟩ : Config (dropProgram extra source counter)) := by
    apply congrArg (Config.mk _)
    funext r
    split_ifs <;> simp_all
  refine ⟨dropConfig extra source counter 2 store ((store source).drop (store counter).length) [],?_,rfl,?_⟩
  · rw [←start]
    exact drop_run extra source counter distinct store (store source) (store counter)
  · funext r
    dsimp only [dropConfig]
    split_ifs <;> simp_all [Function.update]
end Counting.StackMachine.Lookup
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.BooleanFold
open Routine
inductive Kind where
  | conjunction | disjunction
  deriving DecidableEq, Repr
def operation : Kind → Bool → Bool → Bool
  | .conjunction, a, b => a && b
  | .disjunction, a, b => a || b
def pushState (bit : Bool) : Fin 6 := if bit then 4 else 3
def routine {registers : Nat} (kind : Kind) (source accumulator : Fin (registers+2))
    (looping : Bool) : Routine registers where
  states := 5
  code control := match control.val with
    | 0 => .pop source (if looping then 5 else 1) 1 2
    | 1 => .pop accumulator (pushState (operation kind false false))
        (pushState (operation kind false false)) (pushState (operation kind true false))
    | 2 => .pop accumulator (pushState (operation kind false true))
        (pushState (operation kind false true)) (pushState (operation kind true true))
    | 3 => .push accumulator false (if looping then 0 else 5)
    | 4 => .push accumulator true (if looping then 0 else 5)
    | _ => .halt
abbrev single {registers : Nat} (kind : Kind) (source accumulator : Fin (registers+2)) :=
  routine kind source accumulator false
abbrev fold {registers : Nat} (kind : Kind) (source accumulator : Fin (registers+2)) :=
  routine kind source accumulator true
def updated {registers : Nat} (source accumulator : Fin (registers+2))
    (store : Store registers) (remaining : List Bool) (value : Bool) (tail : List Bool) :=
  Function.update (Function.update store source remaining) accumulator (value::tail)
variable {registers : Nat}
theorem iteration (kind : Kind) (source accumulator : Fin (registers+2))
    (distinct : source ≠ accumulator) (looping : Bool) (store : Store registers)
    (bit value : Bool) (rest tail : List Bool)
    (contents : store source=bit::rest) (accumulated : store accumulator=value::tail) :
    Machine.run (step (routine kind source accumulator looping).program) 3 ⟨0,store⟩ =
      some ⟨if looping then 0 else 5,updated source accumulator store rest (operation kind value bit) tail⟩ := by
  cases kind <;> cases bit <;> cases value <;> cases looping <;>
    simp [Machine.run,step,routine,program,contents,accumulated,pushState,operation,
      updated,Function.update_of_ne distinct.symm,Function.update_idem] <;> rfl
theorem single_executes (kind : Kind) (source accumulator : Fin (registers+2))
    (distinct : source ≠ accumulator) (store : Store registers)
    (bit value : Bool) (rest tail : List Bool)
    (contents : store source=bit::rest) (accumulated : store accumulator=value::tail) :
    Executes (single kind source accumulator) store 3
      (updated source accumulator store rest (operation kind value bit) tail) := by
  exact ⟨⟨5,_⟩,iteration kind source accumulator distinct false store bit value rest tail contents accumulated,rfl,rfl⟩
theorem fold_executes (kind : Kind) (source accumulator : Fin (registers+2))
    (distinct : source ≠ accumulator) (store : Store registers)
    (bits : List Bool) (value : Bool) (tail : List Bool)
    (contents : store source=bits) (accumulated : store accumulator=value::tail) :
    Executes (fold kind source accumulator) store (3*bits.length+1)
      (updated source accumulator store [] (bits.foldl (operation kind) value) tail) := by
  induction bits generalizing store value with
  | nil =>
      have same : updated source accumulator store [] value tail=store := by
        simp [updated,←contents,Function.update_eq_self,←accumulated]
      refine ⟨⟨5,store⟩,?_,rfl,same.symm⟩
      simp [Machine.run,step,fold,routine,program,contents]
      try rfl
  | cons bit rest ih =>
      let next := updated source accumulator store rest (operation kind value bit) tail
      have nextSource : next source=rest := by simp [next,updated,distinct]
      have nextAccumulator : next accumulator=operation kind value bit::tail := by simp [next,updated]
      obtain ⟨finish,ran,halted,result⟩ := ih next (operation kind value bit) nextSource nextAccumulator
      refine ⟨finish,?_,halted,?_⟩
      · rw [List.length_cons,show 3*(rest.length+1)+1=3+(3*rest.length+1) by omega,
          Machine.run_add,iteration kind source accumulator distinct true store bit value rest tail contents accumulated,
          Option.bind_some]
        exact ran
      · rw [result]
        simp only [List.foldl_cons,updated,next]
        funext r
        by_cases atSource : r=source
        · subst r; simp [distinct]
        · by_cases atAccumulator : r=accumulator
          · subst r; simp
          · simp [Function.update_of_ne,atSource,atAccumulator]
theorem fold_conjunction (bits : List Bool) (value : Bool) :
    bits.foldl (operation .conjunction) value = (value && bits.all id) := by
  induction bits generalizing value with
  | nil => simp
  | cons bit rest ih => simp only [List.foldl_cons,ih,List.all_cons,operation,id_eq,Bool.and_assoc]
theorem fold_disjunction (bits : List Bool) (value : Bool) :
    bits.foldl (operation .disjunction) value = (value || bits.any id) := by
  induction bits generalizing value with
  | nil => simp
  | cons bit rest ih => simp only [List.foldl_cons,ih,List.any_cons,operation,id_eq,Bool.or_assoc]
end Counting.StackMachine.BooleanFold
end


