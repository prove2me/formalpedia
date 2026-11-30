-- Prove2me | Definitions.hex_89.hex_e2.Def_ADDN_A03_035
-- name    : ADDN_A03_035
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:02:44.275052+00:00
-- url     : https://prove2.me/theorems/89e2a158-f60b-585f-9bbf-c496c1fa5fdc
-- title:
--   ADDN library part A03_035
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagAddCountRead`, `Counting.StackDagParentRemapPositive`, `Counting.StackDagParentRemap`, `Counting.StackDagNodeParent`, `Counting.StackDagReindexRead`, `Counting.DagReferenceEncodingBounds`, `Counting.DagReindexPrefixBounds`, `Counting.StackDagInternSearch`, `Counting.StackDagInternPool`, `Counting.StackDagIntern`, `Counting.DagImportPrefixBounds`, `Counting.DagMessageBounds`, `Counting.DagMessageEncodingBounds`, `Counting.StackDagKeyBounds`, `Counting.StackLexStateLemmas`, `Counting.NetworkVistaDegreeActual` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_021`, `Definitions.Def_ADDN_A02_027`, `Definitions.Def_ADDN_A02_031`, `Definitions.Def_ADDN_A02_049`, `Definitions.Def_ADDN_A02_062`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_20.hex_40.Def_ADDN_A02_021
import Definitions.hex_54.hex_80.Def_ADDN_A02_027
import Definitions.hex_4a.hex_1c.Def_ADDN_A02_031
import Definitions.hex_1b.hex_2e.Def_ADDN_A02_049
import Definitions.hex_aa.hex_e4.Def_ADDN_A02_062
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def readCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (ofProgram (unframeProgram (extra+17) (w 0) (w 6) (w 19)))
    (ofProgram (unframeProgram (extra+17) (w 0) (w 7) (w 19)))
theorem readCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (i c : Nat) (suffix : List Bool)
    (source : store (w 0)=(Encoding.product Encoding.natural Encoding.natural).encode (i,c)++suffix)
    (firstEmpty : store (w 6)=[]) (secondEmpty : store (w 7)=[]) (scratch : store (w 19)=[]) :
    Executes (readCurrent extra w) store (5*(i.bits.length+c.bits.length)+5)
      (Function.update (Function.update (Function.update store (w 0) suffix) (w 6) i.bits) (w 7) c.bits) := by
  have ne (a b : Fin 20) (different : a≠b) : w a≠w b := fun equal=>different (w.injective equal)
  have first:=unframe_canonical_executes (extra+17) (w 0) (w 6) (w 19)
    (ne 0 6 (by decide)) (ne 0 19 (by decide)) (ne 6 19 (by decide)) store
    i.bits (Encoding.frame c.bits++suffix)
    (by simpa only [Encoding.product,Encoding.natural,List.append_assoc] using source) scratch
  rw [firstEmpty,List.append_nil] at first
  let read:=Function.update (Function.update store (w 0) (Encoding.frame c.bits++suffix)) (w 6) i.bits
  have second:=unframe_canonical_executes (extra+17) (w 0) (w 7) (w 19)
    (ne 0 7 (by decide)) (ne 0 19 (by decide)) (ne 7 19 (by decide)) read
    c.bits suffix (by simp [read,w.injective.eq_iff]) (by simp [read,w.injective.eq_iff,scratch])
  have target : read (w 7)=[] := by simp [read,w.injective.eq_iff,secondEmpty]
  rw [target,List.append_nil] at second
  have final : Function.update (Function.update read (w 0) suffix) (w 7) c.bits=
      Function.update (Function.update (Function.update store (w 0) suffix) (w 6) i.bits) (w 7) c.bits := by
    funext r
    by_cases a : r=w 0
    · subst r;simp [read,w.injective.eq_iff]
    · simp [read,Function.update_apply,a]
  rw [final] at second
  simpa only [readCurrent,show 5*i.bits.length+2+1+(5*c.bits.length+2)=5*(i.bits.length+c.bits.length)+5 by omega]
    using first.sequence second
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def parentPredRoles : Binary.PredWorkspace 12 := ⟨![1,3,4,5,6,7,8,9],by decide⟩
def parentLookupRoles : ReferenceWorkspace 6 := ⟨![0,4,2,3,5,6,7,8,9,10,11,12,13,14],by decide⟩
abbrev remapParentPositive : Routine 18 := sequence (Binary.predecessor 12 parentPredRoles)
  (sequence (frameRoutine 17 3 4 19)
    (sequence (referenceLookup 6 parentLookupRoles)
      (sequence (DagValidation.incrementRoutine 17 3 2 19) (clear 4))))
theorem remapParentPositive_executes (store : Store 18) (mapping : List Nat) (code : Nat)
    (source : store 0=(Encoding.list Encoding.natural).encode mapping)
    (query : store 1=code.bits)
    (empty : ∀ r : Fin 20,r≠0 → r≠1 → store r=[]) :
    ∃ time ≤ 2000*((store 0).length+code.size+1)^3,
      Executes remapParentPositive store time
        (Function.update store 2 ((mapping[code-1]?.getD 0)+1).bits) := by
  obtain ⟨predTime,predBound,a⟩:=Binary.predecessor_executes 12 parentPredRoles store code
    (by simp [parentPredRoles,query]) (by
      intro i member;fin_cases i <;> simp_all [parentPredRoles])
  let previous:=Function.update store 3 (code-1).bits
  change Executes _ store predTime previous at a
  have b:=frame_executes_updates 17 (3:Fin 20) 4 19 (by decide) (by decide) (by decide) previous
    (by simp [previous,empty])
  let framed:=Function.update store 4 (Encoding.natural.encode (code-1))
  have bResult : Function.update (Function.update previous 3 []) 4
      (Encoding.frame (previous 3)++previous 4)=framed := by
    funext r
    by_cases a:r=3 <;> by_cases b:r=4 <;> simp [previous,framed,a,b,empty,Encoding.natural]
  rw [bResult] at b
  change Executes _ previous (5*(code-1).bits.length+4) framed at b
  obtain ⟨lookupTime,lookupBound,c⟩:=referenceLookup_executes 6 parentLookupRoles framed mapping (code-1)
    (by simp [framed,parentLookupRoles,source]) (by simp [framed,parentLookupRoles]) (by
      intro i a b c;fin_cases i <;> simp_all [framed,parentLookupRoles])
  let value:=mapping[code-1]?.getD 0
  let found:=Function.update framed 2 value.bits
  change Executes _ framed lookupTime
    (Function.update framed 2 (value.bits++framed 2)) at c
  have emptyOutput : framed 2=[] := by simp [framed,empty]
  rw [emptyOutput,List.append_nil] at c
  obtain ⟨incTime,incBound,d⟩:=DagValidation.increment_natural 17 (3:Fin 20) 2 19
    (by decide) (by decide) (by decide) found (by simp [found,framed,empty])
    (by simp [found,framed,empty]) value (by simp [found])
  let incremented:=Function.update framed 2 (value+1).bits
  have dResult : Function.update found 2 (value+1).bits=incremented := by simp [found,incremented]
  rw [dResult] at d
  have e:=clear_executes (4:Fin 20) incremented
  have headerAt : incremented 4=Encoding.natural.encode (code-1) := by simp [incremented,framed]
  rw [headerAt] at e
  have eResult : Function.update incremented 4 []=Function.update store 2 (value+1).bits := by
    funext r
    by_cases a:r=4 <;> by_cases b:r=2 <;> simp [incremented,framed,a,b,empty]
  rw [eResult] at e
  have valueBits : value.size ≤ (store 0).length := by
    have arrayBound:=Encoding.naturalArray_entry_size_le mapping.toArray (code-1)
    simpa only [value,List.getElem?_toArray,Encoding.array,Encoding.transport,List.toList_toArray,source] using arrayBound
  have predBits : (code-1).size ≤ code.size := Nat.size_le_size (Nat.sub_le _ _)
  change lookupTime ≤ 200*((store 0).length+(Encoding.natural.encode (code-1)).length+1)^3 at lookupBound
  simp only [Encoding.natural_length] at lookupBound
  have raised:=lookupBound.trans (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left
    (by omega : (store 0).length+(2*(code-1).size+1)+1 ≤ 2*((store 0).length+code.size+1)) 3))
  have linear : (store 0).length+code.size+1 ≤ ((store 0).length+code.size+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  simp only [Encoding.bits_length,Encoding.natural_length]
  nlinarith only [raised,linear,predBound,incBound,valueBits,predBits,Nat.zero_le code.size]
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def remapParentCode (mapping : List Nat) (code : Nat) : Nat :=
  if code=0 then 0 else (mapping[code-1]?.getD 0)+1
abbrev remapParent : Routine 18 := sequence (DagValidation.emptyFlag 1 19)
  (branchRoutine 19 (skip 18) remapParentPositive)
theorem remapParent_executes (store : Store 18) (mapping : List Nat) (code : Nat)
    (source : store 0=(Encoding.list Encoding.natural).encode mapping)
    (query : store 1=code.bits)
    (empty : ∀ r : Fin 20,r≠0 → r≠1 → store r=[]) :
    ∃ time ≤ 2100*((store 0).length+code.size+1)^3,
      Executes remapParent store time (Function.update store 2 (remapParentCode mapping code).bits) := by
  have nil_iff : code.bits=[] ↔ code=0 := by
    constructor
    · intro same
      have values:=congrArg Encoding.value same
      simpa only [Encoding.value_bits,Encoding.value] using values
    · rintro rfl;rfl
  have flagging:=DagValidation.emptyFlag_executes (1:Fin 20) 19 store
  let flagged:=Function.update store 19 [decide (code=0)]
  have flagAs : Executes (DagValidation.emptyFlag (1:Fin 20) 19) store
      (DagValidation.emptyFlagCost code.bits) flagged := by
    simpa only [query,empty 19 (by decide) (by decide),nil_iff,flagged] using flagging
  have restored : Function.update flagged 19 []=store := by
    simp only [flagged,Function.update_idem]
    rw [←empty 19 (by decide) (by decide),Function.update_eq_self]
  have flagBound : DagValidation.emptyFlagCost code.bits ≤ 3 := by
    unfold DagValidation.emptyFlagCost
    split <;> omega
  have one : 1 ≤ ((store 0).length+code.size+1)^3 := Nat.one_le_pow _ _ (by omega)
  by_cases zero : code=0
  · have branch:=branch_executes_true (19:Fin 20) (skip 18) remapParentPositive flagged store [] 0
      (by simp [flagged,zero]) (by rw [restored];exact skip_executes store)
    have result : Function.update store 2 (remapParentCode mapping code).bits=store := by
      rw [remapParentCode,if_pos zero]
      change Function.update store 2 []=store
      rw [←empty 2 (by decide) (by decide),Function.update_eq_self]
    rw [result]
    exact ⟨_,by omega,flagAs.sequence branch⟩
  · obtain ⟨time,bound,positive⟩:=remapParentPositive_executes store mapping code source query empty
    have branch:=branch_executes_false (19:Fin 20) (skip 18) remapParentPositive flagged
      (Function.update store 2 ((mapping[code-1]?.getD 0)+1).bits) [] time
      (by simp [flagged,zero]) (by rw [restored];exact positive)
    simpa only [remapParentCode,if_neg zero] using
      (show ∃ time ≤ 2100*((store 0).length+code.size+1)^3,
        Executes remapParent store time
          (Function.update store 2 ((mapping[code-1]?.getD 0)+1).bits) from
        ⟨_,by omega,flagAs.sequence branch⟩)
theorem remapParentCode_referenceMap (mapping : Array Nat) (node : Executable.Node) :
    remapParentCode mapping.toList (node.parent.map (·+1) |>.getD 0)=
      ((Executable.referenceMap mapping node).parent.map (·+1) |>.getD 0) := by
  cases parent : node.parent with
  | none => simp [remapParentCode,Executable.referenceMap,parent]
  | some index => simp [remapParentCode,Executable.referenceMap,parent]
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate.NodeMap
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def parentRoles : Fin 20 ↪ Fin 64 :=
  ⟨![1,41,45,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20],by decide⟩
def buildParent : Routine 62 := mapRegisters parentRoles remapParent
theorem buildParent_executes (store : Store 62) (mapping : Array Nat) (node : Executable.Node)
    (source : store 1=(Encoding.array Encoding.natural).encode mapping)
    (query : store 41=(parentNumber node).bits)
    (empty : ∀ r : Fin 64,r=45 ∨ (4 ≤ r.val ∧ r.val ≤ 20) → store r=[]) :
    ∃ time ≤ 2100*((store 1).length+(parentNumber node).size+1)^3,
      Executes buildParent store time
        (Function.update store 45 (parentNumber (Executable.referenceMap mapping node)).bits) := by
  let localStore : Store 18:=store ∘ parentRoles
  have localEmpty (r : Fin 20) (n0 : r≠0) (n1 : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,parentRoles]
  obtain ⟨time,bound,ran⟩:=remapParent_executes localStore mapping.toList (parentNumber node)
    (by simpa [localStore,parentRoles,Encoding.array,Encoding.transport] using source)
    query localEmpty
  have resultCode : remapParentCode mapping.toList (parentNumber node)=parentNumber (Executable.referenceMap mapping node) :=
    remapParentCode_referenceMap mapping node
  rw [resultCode] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame remapParent parentRoles store
    (Function.update store 45 (parentNumber (Executable.referenceMap mapping node)).bits)
    localStore (Function.update localStore 2 (parentNumber (Executable.referenceMap mapping node)).bits)
    time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [parentRoles,localStore]
  · intro r outside
    have different : r≠45 := fun eq=>outside 2 (by simpa [parentRoles] using eq.symm)
    simp [different]
end Counting.StackMachine.DagUpdate.NodeMap
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def readRoles : AddWorkspace 20 :=
  ⟨![0,1,2,3,6,7,4,5,8,19,10,11,12,13,14,15,16,17,18,9],by decide⟩
def lookupRoles : ReferenceWorkspace 26 :=
  ⟨![1,6,7,10,11,12,13,14,15,16,17,18,19,20],by decide⟩
def readMapped : Routine 38 := sequence (readCurrent 20 readRoles)
  (sequence (frameRoutine 37 4 6 9) (referenceLookup 26 lookupRoles))
def readMappedResult (store : Store 38) (mapping : List Nat) (index count : Nat) (suffix : List Bool) : Store 38 :=
  Function.update (Function.update (Function.update (Function.update store 0 suffix) 5 count.bits)
    6 (Encoding.natural.encode index)) 7 (mapping[index]?.getD 0).bits
theorem readMapped_executes (store : Store 38) (mapping : List Nat) (index count : Nat) (suffix : List Bool)
    (source : store 0=(Encoding.product Encoding.natural Encoding.natural).encode (index,count)++suffix)
    (mapInput : store 1=(Encoding.list Encoding.natural).encode mapping)
    (empty : ∀ r : Fin 40,4 ≤ r.val → r.val ≤ 20 → store r=[]) :
    ∃ time ≤ 10*index.bits.length+5*count.bits.length+
        200*((store 1).length+(Encoding.natural.encode index).length+1)^3+11,
      Executes readMapped store time (readMappedResult store mapping index count suffix) := by
  have reading:=readCurrent_executes 20 readRoles store index count suffix source
    (empty 4 (by decide) (by decide)) (empty 5 (by decide) (by decide)) (empty 9 (by decide) (by decide))
  let read:=Function.update (Function.update (Function.update store 0 suffix) 4 index.bits) 5 count.bits
  change Executes (readCurrent 20 readRoles) store (5*(index.bits.length+count.bits.length)+5) read at reading
  have framing:=frame_executes 37 (4:Fin 40) 6 9 (by decide) (by decide) (by decide) read
    (by simp [read,empty])
  have indexAt : read 4=index.bits := by simp [read]
  rw [indexAt] at framing
  let framed:=Function.update (Function.update (Function.update store 0 suffix) 5 count.bits) 6 (Encoding.natural.encode index)
  have frameResultEq : frameResult 37 (4:Fin 40) 6 9 read=framed := by
    funext r
    by_cases r4 : r=4
    · subst r;simp [frameResult,framed,empty]
    · by_cases r6 : r=6
      · subst r;simp [frameResult,framed,read,empty,Encoding.natural]
      · by_cases r9 : r=9
        · subst r;simp [frameResult,framed,empty]
        · by_cases r0 : r=0 <;> by_cases r5 : r=5 <;>
            simp [frameResult,framed,read,r0,r4,r5,r6,r9]
  rw [frameResultEq] at framing
  have lookupEmpty (j : Fin 14) (n0 : j≠0) (n1 : j≠1) (n2 : j≠2) : framed (lookupRoles j)=[] := by
    fin_cases j <;> simp_all [lookupRoles,framed]
  obtain ⟨lookupTime,lookupBound,lookupRun⟩:=referenceLookup_executes 26 lookupRoles framed mapping index
    (by simp [lookupRoles,framed,mapInput]) (by simp [lookupRoles,framed]) lookupEmpty
  have mapAt : framed (lookupRoles 0)=store 1 := by simp [lookupRoles,framed]
  have queryAt : framed (lookupRoles 1)=Encoding.natural.encode index := by simp [lookupRoles,framed]
  have outputAt : framed (lookupRoles 2)=[] := by simp [lookupRoles,framed,empty]
  rw [mapAt,queryAt] at lookupBound
  rw [outputAt,List.append_nil] at lookupRun
  refine ⟨5*(index.bits.length+count.bits.length)+5+1+(5*index.bits.length+4+1+lookupTime),by omega,?_⟩
  exact reading.sequence (framing.sequence lookupRun)
end Counting.StackMachine.DagUpdate.Reindex
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
private theorem pair_sequence_cons (edge : Nat×Nat) (edges : List (Nat×Nat)) :
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) (edge::edges)).length=
      2*edge.1.size+1+(2*edge.2.size+1)+
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length := by
  change ((Encoding.natural.encode edge.1++Encoding.natural.encode edge.2)++
    Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges).length=_
  simp only [List.length_append,Encoding.natural_length]
theorem reindex_encoded_length (mapping : Array Nat) (source initial : List (Nat×Nat)) (width : Nat)
    (bounded : ∀ edge∈source,(mapping[edge.1]?.getD 0).size ≤ width) :
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural)
      (source.foldl (fun acc edge=>addCount (mapping[edge.1]?.getD 0) edge.2 acc) initial)).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) initial).length+
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) source).length+
        2*source.length*width := by
  induction source generalizing initial with
  | nil => simp [Encoding.sequence]
  | cons edge source ih =>
    have first:=addCount_encoded_length (mapping[edge.1]?.getD 0) edge.2 initial
    have key:=bounded edge (by simp)
    have tail:=ih (addCount (mapping[edge.1]?.getD 0) edge.2 initial)
      (fun next member=>bounded next (by simp [member]))
    simp only [List.foldl_cons,List.length_cons,pair_sequence_cons]
    nlinarith only [first,key,tail,Nat.zero_le edge.1.size]
theorem referenceMap_incoming_encoded_length (mapping : Array Nat) (node : Node) (width : Nat)
    (bounded : ∀ i : Nat,(mapping[i]?.getD 0).size ≤ width) :
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) (referenceMap mapping node).incoming).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming).length+
        2*node.incoming.length*width := by
  simpa only [referenceMap,Encoding.sequence,List.length_nil,Nat.zero_add] using
    reindex_encoded_length mapping node.incoming [] width (fun edge _=>bounded edge.1)
private theorem successor_bits (n width : Nat) (bounded : n.size ≤ width) :
    (n+1).size ≤ width+1 := by
  have value : n+1 ≤ 2^width := by have := Nat.size_le.mp bounded;omega
  simpa only [Nat.size_pow] using Nat.size_le_size value
private theorem node_length_fields (node : Node) :
    (Encoding.node.encode node).length=
      2*node.level.size+1+(2*(node.parent.map (·+1) |>.getD 0).size+1)+1+
      (2*node.degree.size+1)+(2*node.incoming.length.size+1)+
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) node.incoming).length := by
  simp only [Encoding.node,Encoding.transport,Encoding.nodeFields,Encoding.product,Encoding.optionalNatural,
    Encoding.boolean,Encoding.list,List.length_append,Encoding.natural_length,List.length_cons,List.length_nil]
  omega
theorem referenceMap_encoded_length (mapping : Array Nat) (node : Node) (width : Nat)
    (bounded : ∀ i : Nat,(mapping[i]?.getD 0).size ≤ width) :
    (Encoding.node.encode (referenceMap mapping node)).length ≤
      (Encoding.node.encode node).length+2*width*(node.incoming.length+1)+2 := by
  have incoming:=referenceMap_incoming_encoded_length mapping node width bounded
  have header:=Nat.size_le_size (referenceMap_incoming_length mapping node)
  have parent : ((referenceMap mapping node).parent.map (·+1) |>.getD 0).size ≤ width+1 := by
    cases original : node.parent with
    | none => simp [referenceMap,original]
    | some index =>
      simpa only [referenceMap,original,Option.map_some,Option.getD_some] using
        successor_bits (mapping[index]?.getD 0) width (bounded index)
  rw [node_length_fields,node_length_fields]
  change (2*node.level.size+1)+(2*((referenceMap mapping node).parent.map (·+1) |>.getD 0).size+1)+1+
    (2*node.degree.size+1)+(2*(referenceMap mapping node).incoming.length.size+1)+
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) (referenceMap mapping node).incoming).length ≤ _
  nlinarith only [incoming,header,parent,Nat.zero_le (node.parent.map (·+1) |>.getD 0).size]
theorem referenceMap_encoded_polynomial (mapping : Array Nat) (node : Node) :
    (Encoding.node.encode (referenceMap mapping node)).length ≤
      5*((Encoding.node.encode node).length+((Encoding.array Encoding.natural).encode mapping).length+1)^2 := by
  let A:=(Encoding.node.encode node).length
  let B:=((Encoding.array Encoding.natural).encode mapping).length
  have result:=referenceMap_encoded_length mapping node B (Encoding.naturalArray_entry_size_le mapping)
  have edges:=incoming_length_le_bits node.incoming
  have source : node.incoming.length ≤ A := by
    dsimp only [A]
    rw [node_length_fields]
    omega
  have raised:=Nat.mul_le_mul_left (2*B) (Nat.add_le_add_right source 1)
  change _ ≤ 5*(A+B+1)^2
  change _ ≤ A+2*B*(node.incoming.length+1)+2 at result
  nlinarith only [result,raised,Nat.zero_le A,Nat.zero_le B]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
private theorem prefix_sequence_length {α : Type} (codec : Encoding.Codec α) (visited source : List α)
    (before : visited.IsPrefix source) :
    (Encoding.sequence codec visited).length ≤ (Encoding.sequence codec source).length := by
  obtain ⟨suffix,rfl⟩:=before
  simp only [Encoding.sequence_length,List.map_append,List.sum_append]
  omega
theorem reindexPrefix_encoded_polynomial (mapping : Array Nat)
    (visited source initial : List (Nat×Nat)) (before : visited.IsPrefix source) :
    ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode
      (visited.foldl (fun acc edge=>addCount (mapping[edge.1]?.getD 0) edge.2 acc) initial)).length ≤
      5*(((Encoding.array Encoding.natural).encode mapping).length+
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) source).length+
        (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) initial).length+1)^2 := by
  let A:=(Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) initial).length
  let B:=((Encoding.array Encoding.natural).encode mapping).length
  let C:=(Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) source).length
  let output:=visited.foldl (fun acc edge=>addCount (mapping[edge.1]?.getD 0) edge.2 acc) initial
  have prefixBits:=prefix_sequence_length (Encoding.product Encoding.natural Encoding.natural) visited source before
  have prefixCount:=(incoming_length_le_bits visited).trans prefixBits
  have initialCount:=incoming_length_le_bits initial
  have count:=reindex_length_le mapping visited initial
  have header : output.length.size ≤ output.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have payload:=reindex_encoded_length mapping visited initial B
    (fun edge _=>Encoding.naturalArray_entry_size_le mapping edge.1)
  have scaled:=Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 prefixCount)
  change visited.length ≤ C at prefixCount
  change initial.length ≤ A at initialCount
  change output.length ≤ initial.length+visited.length at count
  change (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) output).length ≤
    A+(Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) visited).length+
      2*visited.length*B at payload
  change (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) visited).length ≤ C at prefixBits
  change 2*visited.length*B ≤ 2*C*B at scaled
  change (Encoding.natural.encode output.length++
    Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) output).length ≤ 5*(B+C+A+1)^2
  simp only [List.length_append,Encoding.natural_length]
  nlinarith only [header,count,initialCount,prefixCount,payload,prefixBits,scaled,
    Nat.zero_le A,Nat.zero_le B,Nat.zero_le C]
end Counting.Executable
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def scanRoles : Fin 32 ↪ Fin 64 := ⟨fun r=>⟨r.val+4,by have:=r.isLt;omega⟩,by
  intro a b equal
  apply Fin.ext
  have value := congrArg (fun r : Fin 64=>r.val) equal
  dsimp at value
  omega⟩
def searchQueryRoles : Fin 4 ↪ Fin 64 := ⟨![1,21,36,37],by decide⟩
def searchTable : Routine 62 :=
  sequence (ofProgram (ListPrograms.copyProgram 61 0 4 36))
    (sequence (copyReverse 60 searchQueryRoles)
      (sequence (pushBit 5 true) (sequence (pushBit 23 false)
        (sequence (mapRegisters scanRoles scan) (sequence (clear 5) (clear 21))))))
def searched (store : Store 62) (query : Executable.Node) (nodes : List Executable.Node) : Store 62 :=
  Function.update (Function.update store 23 [(Executable.firstIndex query nodes).isSome]) 22
    (List.replicate ((Executable.firstIndex query nodes).getD nodes.length) true)
theorem searchTable_executes (store : Store 62) (nodes : List Executable.Node) (query : Executable.Node)
    (source : store 0=(Encoding.list Encoding.node).encode nodes)
    (queryAt : store 1=Encoding.node.encode query)
    (empty : ∀ r : Fin 64,4 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 6000*((store 0).length+(store 1).length+1)^4,
      Executes searchTable store time (searched store query nodes) := by
  have sourceCopy := copy_executes 61 (0:Fin 64) 4 36 (by decide) (by decide) (by decide)
    store (empty 36 (by decide) (by decide))
  rw [empty 4 (by decide) (by decide),List.append_nil] at sourceCopy
  let copied := Function.update store 4 (store 0)
  have queryCopy := copyReverse_executes 60 searchQueryRoles copied
    (by simp [copied,searchQueryRoles,empty]) (by simp [copied,searchQueryRoles,empty])
  have sourceQuery : copied (searchQueryRoles 0)=store 1 := by simp [copied,searchQueryRoles]
  have targetQuery : copied (searchQueryRoles 1)=[] := by simp [copied,searchQueryRoles,empty]
  rw [sourceQuery,targetQuery,List.append_nil] at queryCopy
  let queryCopied := Function.update copied 21 (store 1).reverse
  have statusPush := pushBit_executes (5:Fin 64) true queryCopied
  have statusEmpty : queryCopied 5=[] := by simp [queryCopied,copied,empty]
  rw [statusEmpty] at statusPush
  let initialized := Function.update queryCopied 5 [true]
  have foundPush := pushBit_executes (23:Fin 64) false initialized
  have foundEmpty : initialized 23=[] := by simp [initialized,queryCopied,copied,empty]
  rw [foundEmpty] at foundPush
  let ready := Function.update initialized 23 [false]
  let localStore : Store 30 := ready ∘ scanRoles
  obtain ⟨scanTime,scanBound,scanRun⟩ := scan_executes localStore query nodes []
    (by simpa [localStore,scanRoles,ready,initialized,queryCopied,copied] using source)
    (by simp [localStore,scanRoles,ready,initialized,queryCopied,queryAt])
    (by simp [localStore,scanRoles,ready,initialized])
    (by simp [localStore,scanRoles,ready])
    (by simp [localStore,scanRoles,ready,initialized,queryCopied,copied,empty]) (by
      intro r member
      fin_cases r <;> simp_all [localStore,scanRoles,ready,initialized,queryCopied,copied])
  let checked := Function.update (Function.update (Function.update ready 4 [])
    23 [(Executable.firstIndex query nodes).isSome]) 22
    (List.replicate ((Executable.firstIndex query nodes).getD nodes.length) true)
  have relocated : Executes (mapRegisters scanRoles scan) ready scanTime checked := by
    apply relocate_executes_frame scan scanRoles ready checked localStore
      (searchResult localStore query nodes []) scanTime rfl _ _ scanRun
    · intro r
      fin_cases r <;> simp [checked,searchResult,localStore,scanRoles]
    · intro r outside
      have n4 : r≠4 := fun eq=>outside 0 (by simpa [scanRoles] using eq.symm)
      have n22 : r≠22 := fun eq=>outside 18 (by simpa [scanRoles] using eq.symm)
      have n23 : r≠23 := fun eq=>outside 19 (by simpa [scanRoles] using eq.symm)
      simp [checked,n4,n22,n23]
  have clearStatus := clear_executes (5:Fin 64) checked
  have statusAt : checked 5=[true] := by simp [checked,ready,initialized]
  rw [statusAt] at clearStatus
  let noStatus := Function.update checked 5 []
  have clearQuery := clear_executes (21:Fin 64) noStatus
  have queryValue : noStatus 21=(store 1).reverse := by
    simp [noStatus,checked,ready,initialized,queryCopied]
  rw [queryValue,List.length_reverse] at clearQuery
  have final : Function.update noStatus 21 []=searched store query nodes := by
    funext r
    fin_cases r <;> simp [noStatus,checked,ready,initialized,queryCopied,copied,searched,empty]
  rw [final] at clearQuery
  refine ⟨_,?_,sourceCopy.sequence (queryCopy.sequence (statusPush.sequence
    (foundPush.sequence (relocated.sequence (clearStatus.sequence clearQuery)))))⟩
  have localInput : localStore 0=store 0 := by simp [localStore,scanRoles,ready,initialized,queryCopied,copied]
  have localQuery : (localStore 17).length=(store 1).length := by
    simp [localStore,scanRoles,ready,initialized,queryCopied]
  rw [localInput,localQuery] at scanBound
  let K := (store 0).length+(store 1).length+1
  have positive : 1 ≤ K := by omega
  have fields : (store 0).length+(store 1).length ≤ K := by omega
  have linear : K ≤ K^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^4 := one_le_pow₀ positive
  change _ ≤ 6000*K^4
  change scanTime ≤ 5000*K^4 at scanBound
  simp only [List.length_cons,List.length_nil]
  nlinarith only [scanBound,fields,linear,one]
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def appendRoles : Fin 10 ↪ Fin 64 := ⟨![0,1,22,2,4,5,6,7,8,9],by decide⟩
def selectPool : Routine 62 := branchRoutine 23
  (ofProgram (ListPrograms.copyProgram 61 0 2 4))
  (mapRegisters appendRoles appendCanonical)
theorem firstIndex_getD_le_length (query : Executable.Node) (nodes : List Executable.Node) :
    (Executable.firstIndex query nodes).getD nodes.length ≤ nodes.length := by
  cases found : Executable.firstIndex query nodes with
  | none => simp
  | some index =>
    have inside := (Executable.firstIndex_some_iff query nodes index).mp found
    simpa using Nat.le_of_lt inside.choose
theorem selectPool_executes (store : Store 62) (nodes : List Executable.Node) (query : Executable.Node)
    (source : store 0=(Encoding.list Encoding.node).encode nodes)
    (queryAt : store 1=Encoding.node.encode query)
    (foundAt : store 23=[(Executable.firstIndex query nodes).isSome])
    (indexAt : store 22=List.replicate ((Executable.firstIndex query nodes).getD nodes.length) true)
    (outputEmpty : store 2=[]) (empty : ∀ r : Fin 64,4 ≤ r.val → r.val ≤ 9 → store r=[]) :
    ∃ time ≤ 1000*((store 0).length+(store 1).length+1)^2,
      Executes selectPool store time
        (Function.update (Function.update store 23 []) 2
          ((Encoding.array Encoding.node).encode (Executable.intern nodes.toArray query).1)) := by
  let ready := Function.update store 23 []
  let K := (store 0).length+(store 1).length+1
  have positive : 1 ≤ K := by omega
  have square : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^2 := one_le_pow₀ positive
  cases found : Executable.firstIndex query nodes with
  | some index =>
    have copying := copy_executes 61 (0:Fin 64) 2 4 (by decide) (by decide) (by decide)
      ready (by simp [ready,empty])
    have value : ready 0=store 0 := by simp [ready]
    have vacant : ready 2=[] := by simp [ready,outputEmpty]
    rw [value,vacant,List.append_nil] at copying
    have ran := branch_executes_true (23:Fin 64) (ofProgram (ListPrograms.copyProgram 61 0 2 4))
      (mapRegisters appendRoles appendCanonical) store (Function.update ready 2 (store 0)) []
      (5*(store 0).length+2) (by simpa [found] using foundAt) copying
    refine ⟨1+(5*(store 0).length+2),?_,?_⟩
    · change _ ≤ 1000*K^2
      have sourceBound : (store 0).length ≤ K := by omega
      omega
    · simpa only [selectPool,Executable.intern_toArray,found,Encoding.array,Encoding.transport,
        List.toList_toArray,source,ready] using ran
  | none =>
    let localStore : Store 8 := ready ∘ appendRoles
    obtain ⟨time,bound,appending⟩ := appendCanonical_executes_polynomial Encoding.node nodes query localStore
      (by simpa [localStore,ready,appendRoles] using source)
      (by simpa [localStore,ready,appendRoles] using queryAt)
      (by simpa [localStore,ready,appendRoles,found] using indexAt) (by
        intro r lower
        fin_cases r <;> simp_all [localStore,ready,appendRoles])
    let result := Function.update ready 2 ((Encoding.list Encoding.node).encode (nodes++[query]))
    have relocated : Executes (mapRegisters appendRoles appendCanonical) ready time result := by
      apply relocate_executes_frame appendCanonical appendRoles ready result localStore
        (Function.update localStore 3 ((Encoding.list Encoding.node).encode (nodes++[query]))) time rfl _ _ appending
      · intro r
        fin_cases r <;> simp [result,localStore,appendRoles]
      · intro r outside
        have different : r≠2 := fun eq=>outside 3 (by simpa [appendRoles] using eq.symm)
        simp [result,different]
    have ran := branch_executes_false (23:Fin 64) (ofProgram (ListPrograms.copyProgram 61 0 2 4))
      (mapRegisters appendRoles appendCanonical) store result [] time
      (by simpa [found] using foundAt) relocated
    refine ⟨1+time,?_,?_⟩
    · have countLength : (localStore 2).length=nodes.length := by
        simp [localStore,ready,appendRoles,indexAt,found]
      have sourceValue : localStore 0=store 0 := by simp [localStore,ready,appendRoles]
      have queryValue : localStore 1=store 1 := by simp [localStore,ready,appendRoles]
      rw [countLength,sourceValue,queryValue] at bound
      have countBound : nodes.length ≤ (store 0).length := by
        have count := DagValidation.node_sequence_count_le nodes
        rw [source]
        simp only [Encoding.list,List.length_append]
        omega
      have base : nodes.length+(store 0).length+(store 1).length+1 ≤ 2*K := by omega
      have powered := Nat.pow_le_pow_left base 2
      change _ ≤ 1000*K^2
      nlinarith only [bound,powered,one]
    · simpa only [selectPool,Executable.intern_toArray,found,Encoding.array,Encoding.transport,
        List.toList_toArray,result,ready] using ran
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.StackMachine.DagUpdate.Intern
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def internNode : Routine 62 := sequence searchTable
  (sequence selectPool (ofProgram (Unary.toBinaryProgram 61 22 3 4)))
theorem intern_index_first (nodes : List Executable.Node) (query : Executable.Node) :
    (Executable.intern nodes.toArray query).2=(Executable.firstIndex query nodes).getD nodes.length := by
  rw [Executable.intern_toArray]
  cases Executable.firstIndex query nodes <;> rfl
theorem internNode_executes (store : Store 62) (nodes : List Executable.Node) (query : Executable.Node)
    (source : store 0=(Encoding.list Encoding.node).encode nodes)
    (queryAt : store 1=Encoding.node.encode query)
    (empty : ∀ r : Fin 64,2 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 8000*((store 0).length+(store 1).length+1)^4,
      Executes internNode store time
        (Function.update (Function.update store 2
          ((Encoding.array Encoding.node).encode (Executable.intern nodes.toArray query).1))
          3 (Executable.intern nodes.toArray query).2.bits) := by
  obtain ⟨searchTime,searchBound,searchRun⟩ := searchTable_executes store nodes query source queryAt
    (fun r lower upper=>empty r (by omega) upper)
  let ready := searched store query nodes
  obtain ⟨poolTime,poolBound,poolRun⟩ := selectPool_executes ready nodes query
    (by simp [ready,searched,source]) (by simp [ready,searched,queryAt])
    (by simp [ready,searched]) (by simp [ready,searched])
    (by simp [ready,searched,empty]) (by
      intro r lower upper
      have n22 : r≠22 := by intro eq;subst r;norm_num at upper
      have n23 : r≠23 := by intro eq;subst r;norm_num at upper
      simp [ready,searched,n22,n23,empty r (by omega) (by omega)])
  let updated := Function.update (Function.update ready 23 []) 2
    ((Encoding.array Encoding.node).encode (Executable.intern nodes.toArray query).1)
  let index := (Executable.firstIndex query nodes).getD nodes.length
  obtain ⟨binaryTime,binaryBound,binaryRun⟩ := toBinary_executes 61 (22:Fin 64) 3 4
    (by decide) (by decide) (by decide) updated 0
    (by simp [updated,ready,searched,empty]) (by simp [updated,ready,searched,empty])
  have indexValue : updated 22=List.replicate index true := by simp [updated,ready,searched,index]
  rw [indexValue,List.length_replicate,Nat.zero_add] at binaryRun binaryBound
  have final : Function.update (Function.update updated 22 []) 3 index.bits=
      Function.update (Function.update store 2
        ((Encoding.array Encoding.node).encode (Executable.intern nodes.toArray query).1))
        3 (Executable.intern nodes.toArray query).2.bits := by
    rw [intern_index_first]
    funext r
    fin_cases r <;> simp [updated,ready,searched,index,empty]
  rw [final] at binaryRun
  refine ⟨_,?_,searchRun.sequence (poolRun.sequence binaryRun)⟩
  have sourceSame : ready 0=store 0 := by simp [ready,searched]
  have querySame : ready 1=store 1 := by simp [ready,searched]
  rw [sourceSame,querySame] at poolBound
  have nodesBound : nodes.length ≤ (store 0).length := by
    have count := DagValidation.node_sequence_count_le nodes
    rw [source]
    simp only [Encoding.list,List.length_append]
    omega
  have indexBound := firstIndex_getD_le_length query nodes
  change index ≤ nodes.length at indexBound
  let K := (store 0).length+(store 1).length+1
  have positive : 1 ≤ K := by omega
  have indexK : index ≤ K := by omega
  have nextK : index+1 ≤ K := by omega
  have multiplication := Nat.mul_le_mul indexK nextK
  have square : K^2 ≤ K^4 := pow_le_pow_right₀ positive (by decide)
  have one : 1 ≤ K^4 := one_le_pow₀ positive
  change searchTime ≤ 6000*K^4 at searchBound
  change poolTime ≤ 1000*K^2 at poolBound
  change _ ≤ 8000*K^4
  nlinarith only [binaryBound,multiplication,square,one,searchBound,poolBound]
theorem internNode_executes_array (store : Store 62) (nodes : Array Executable.Node) (query : Executable.Node)
    (source : store 0=(Encoding.array Encoding.node).encode nodes)
    (queryAt : store 1=Encoding.node.encode query)
    (empty : ∀ r : Fin 64,2 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 8000*((store 0).length+(store 1).length+1)^4,
      Executes internNode store time
        (Function.update (Function.update store 2
          ((Encoding.array Encoding.node).encode (Executable.intern nodes query).1))
          3 (Executable.intern nodes query).2.bits) := by
  simpa only [Array.toArray_toList] using internNode_executes store nodes.toList query source queryAt empty
end Counting.StackMachine.DagUpdate.Intern
end
section
namespace Counting.Executable
set_option backward.isDefEq.respectTransparency false
def importStep (state : Array Node × Array Nat) (node : Node) : Array Node × Array Nat :=
  let next := intern state.1 (referenceMap state.2 node)
  (next.1,state.2.push next.2)
private theorem push_lookup_le (mapping : Array Nat) (value bound : Nat)
    (old : ∀ (i : Nat), mapping[i]?.getD 0  ≤  bound) (new : value  ≤  bound) :
    ∀ (i : Nat), (mapping.push value)[i]?.getD 0  ≤  bound := by
  intro i
  by_cases inside : i < mapping.size
  · simpa only [Array.getElem?_push_lt inside,Array.getElem?_eq_getElem inside] using old i
  · by_cases last : i=mapping.size
    · subst i
      simpa only [Array.getElem?_push_size,Option.getD_some] using new
    · have outside : (mapping.push value).size ≤ i := by simp only [Array.size_push];omega
      simp only [Array.getElem?_eq_none outside,Option.getD_none]
      exact Nat.zero_le _
private theorem incoming_le_node_bits (node : Node) :
    node.incoming.length  ≤  (Encoding.node.encode node).length := by
  have entries:=incoming_length_le_bits node.incoming
  rw [Encoding.node_length]
  unfold Encoding.nodeBits
  rw [Encoding.sequence_length] at entries
  simp only [Encoding.product,List.length_append,Encoding.natural_length] at entries
  omega
private theorem referenceMap_uniform (mapping : Array Nat) (node : Node) (width : Nat)
    (bounded : ∀ (i : Nat),mapping[i]?.getD 0 ≤ width) :
    (Encoding.node.encode (referenceMap mapping node)).length  ≤ 
      (2*width+3)*((Encoding.node.encode node).length+1) := by
  have lengths : ∀ (i : Nat),(mapping[i]?.getD 0).size ≤ width := by
    intro i
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (bounded i)
  have mapped:=referenceMap_encoded_length mapping node width lengths
  have entries:=incoming_le_node_bits node
  have product:=Nat.mul_le_mul_left (2*width) (Nat.add_le_add_right entries 1)
  nlinarith only [mapped,product,Nat.zero_le (Encoding.node.encode node).length]
private theorem intern_payload_le (pool : Array Node) (node : Node) :
    (Encoding.sequence Encoding.node (intern pool node).1.toList).length  ≤ 
      (Encoding.sequence Encoding.node pool.toList).length+(Encoding.node.encode node).length := by
  unfold intern
  split
  · exact Nat.le_add_right _ _
  · simp only [Array.toList_push,Encoding.sequence_length,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,le_refl]
theorem importFold_payload_bound (nodes : List Node) (state : Array Node × Array Nat) (width : Nat)
    (capacity : state.1.size+nodes.length ≤ width)
    (bounded : ∀ (i : Nat),state.2[i]?.getD 0 ≤ width) :
    (Encoding.sequence Encoding.node (nodes.foldl importStep state).1.toList).length  ≤ 
      (Encoding.sequence Encoding.node state.1.toList).length+
        (2*width+3)*((Encoding.sequence Encoding.node nodes).length+nodes.length) ∧
    (∀ (i : Nat),(nodes.foldl importStep state).2[i]?.getD 0 ≤ width) := by
  induction nodes generalizing state with
  | nil => simpa only [List.foldl_nil,Encoding.sequence,List.length_nil,Nat.add_zero,Nat.mul_zero]
      using And.intro (Nat.le_refl _) bounded
  | cons node nodes ih =>
    have size:=intern_size_le_succ state.1 (referenceMap state.2 node)
    have capacityNext : (importStep state node).1.size+nodes.length ≤ width := by
      change (intern state.1 (referenceMap state.2 node)).1.size+nodes.length ≤ width
      simp only [List.length_cons] at capacity
      omega
    have index:=intern_index_lt state.1 (referenceMap state.2 node)
    have nextBound : ∀ (i : Nat),(importStep state node).2[i]?.getD 0 ≤ width := by
      apply push_lookup_le _ _ _ bounded
      simp only [List.length_cons] at capacity
      omega
    obtain ⟨remaining,finalBound⟩:=ih (importStep state node) capacityNext nextBound
    have mapped:=referenceMap_uniform state.2 node width bounded
    have first:=intern_payload_le state.1 (referenceMap state.2 node)
    refine ⟨?_,finalBound⟩
    simp only [List.foldl_cons,Encoding.sequence,List.length_append,List.length_cons]
    change (Encoding.sequence Encoding.node (nodes.foldl importStep (importStep state node)).1.toList).length ≤ 
      (Encoding.sequence Encoding.node (intern state.1 (referenceMap state.2 node)).1.toList).length+
        (2*width+3)*((Encoding.sequence Encoding.node nodes).length+nodes.length) at remaining
    nlinarith only [remaining,mapped,first]
theorem importFold_mapping_size (nodes : List Node) (state : Array Node × Array Nat) :
    (nodes.foldl importStep state).2.size=state.2.size+nodes.length := by
  induction nodes generalizing state with
  | nil => simp
  | cons node nodes ih =>
    simp only [List.foldl_cons,ih,importStep,Array.size_push,List.length_cons]
    omega
theorem importFold_encoded_polynomial (pool : Array Node) (nodes : List Node) :
    ((Encoding.array Encoding.node).encode (nodes.foldl importStep (pool,#[])).1).length  ≤ 
      20*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+1)^2 ∧
    ((Encoding.array Encoding.natural).encode (nodes.foldl importStep (pool,#[])).2).length  ≤ 
      10*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+1)^2 := by
  let state:=nodes.foldl importStep (pool,#[])
  let P:=((Encoding.array Encoding.node).encode pool).length
  let S:=((Encoding.list Encoding.node).encode nodes).length
  let K:=P+S+1
  let width:=pool.size+nodes.length
  have poolCount : pool.size ≤ P := Encoding.array_size_le_length _ _
    (fun node _=>Encoding.node_positive_length node)
  have sourceCount : nodes.length ≤ S := by
    have count:=Encoding.node_sequence_length nodes
    dsimp only [S]
    rw [Encoding.list_length]
    simpa only [Encoding.node_length] using count.trans (Nat.le_add_left _ _)
  have sourcePayload : (Encoding.sequence Encoding.node nodes).length ≤ S := by
    dsimp only [S]
    simp only [Encoding.list,List.length_append]
    omega
  have poolPayload : (Encoding.sequence Encoding.node pool.toList).length ≤ P := by
    dsimp only [P]
    simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append]
    omega
  have widthK : width ≤ K := by dsimp only [width,K];omega
  have ⟨payload,mapping⟩:=importFold_payload_bound nodes (pool,#[]) width le_rfl (by simp)
  have count : state.1.size ≤ width := importFold_size_le nodes (pool,#[])
  have header : state.1.size.size ≤ width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans count
  have mapCount : state.2.size=nodes.length := by
    simpa only [Array.size_empty,Nat.zero_add] using importFold_mapping_size nodes (pool,#[])
  have mapMember : ∀ value∈state.2.toList,value ≤ width := by
    intro value member
    obtain ⟨i,inside,equal⟩:=List.mem_iff_getElem.mp member
    have insideArray : i < state.2.size := by simpa only [Array.length_toList] using inside
    have bound:=mapping i
    change state.2[i]?.getD 0 ≤ width at bound
    rw [Array.getElem?_eq_getElem insideArray,Option.getD_some] at bound
    simpa only [←equal,Array.getElem_toList] using bound
  have mapLength:=Encoding.natural_list_length_le state.2.toList width mapMember
  have widthBits : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  have sourceBits : nodes.length.size ≤ nodes.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have payloadProduct:=Nat.mul_le_mul (show 2*width+3 ≤ 2*K+3 by omega)
    (show (Encoding.sequence Encoding.node nodes).length+nodes.length ≤ 2*K by omega)
  have mappingProduct:=Nat.mul_le_mul (show nodes.length ≤ K by omega)
    (show 2*width.size+1 ≤ 2*K+1 by omega)
  have positive : 1 ≤ K := by dsimp only [K];omega
  constructor
  · change ((Encoding.array Encoding.node).encode state.1).length ≤ 20*K^2
    rw [Encoding.array_length,←Encoding.sequence_length]
    change (Encoding.sequence Encoding.node state.1.toList).length ≤ 
      (Encoding.sequence Encoding.node pool.toList).length+
        (2*width+3)*((Encoding.sequence Encoding.node nodes).length+nodes.length) at payload
    have pK : P ≤ K := by dsimp only [K];omega
    nlinarith only [header,widthK,payloadProduct,payload,poolPayload,positive,pK]
  · change ((Encoding.list Encoding.natural).encode state.2.toList).length ≤ 10*K^2
    simp only [Array.length_toList,mapCount] at mapLength
    have sourceK : nodes.length ≤ K := by dsimp only [K];omega
    nlinarith only [mapLength,sourceBits,sourceK,mappingProduct,positive]
private theorem sequence_take_length_le {α : Type} (codec : Encoding.Codec α)
    (nodes : List α) (count : Nat) :
    (Encoding.sequence codec (nodes.take count)).length≤(Encoding.sequence codec nodes).length := by
  induction nodes generalizing count with
  | nil => simp [Encoding.sequence]
  | cons node nodes ih =>
    cases count with
    | zero => simp [Encoding.sequence]
    | succ count =>
      simpa only [List.take_succ_cons,Encoding.sequence,List.length_append] using
        Nat.add_le_add_left (ih count) (codec.encode node).length
private theorem list_take_length_le {α : Type} (codec : Encoding.Codec α)
    (nodes : List α) (count : Nat) :
    ((Encoding.list codec).encode (nodes.take count)).length≤((Encoding.list codec).encode nodes).length := by
  have payload:=sequence_take_length_le codec nodes count
  have takeCount : (nodes.take count).length ≤ nodes.length := by
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have header:=Nat.size_le_size takeCount
  simp only [Encoding.list,List.length_append,Encoding.natural_length]
  omega
def importPrefixState (pool : Array Node) (nodes : List Node) (count : Nat) : Array Node × Array Nat :=
  (nodes.take count).foldl importStep (pool,#[])
theorem importPrefix_encoded_polynomial (pool : Array Node) (nodes : List Node) (count : Nat) :
    ((Encoding.array Encoding.node).encode (importPrefixState pool nodes count).1).length ≤
      20*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+1)^2 ∧
    ((Encoding.array Encoding.natural).encode (importPrefixState pool nodes count).2).length ≤
      10*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+1)^2 := by
  have bounded:=importFold_encoded_polynomial pool (nodes.take count)
  have taken:=list_take_length_le Encoding.node nodes count
  have base := Nat.add_le_add_right
    (Nat.add_le_add_left taken ((Encoding.array Encoding.node).encode pool).length) 1
  have power:=Nat.pow_le_pow_left base 2
  exact ⟨bounded.1.trans (Nat.mul_le_mul_left 20 power),
    bounded.2.trans (Nat.mul_le_mul_left 10 power)⟩
theorem importVista_encoded_polynomial (pool : Array Node) (source : Vista) :
    ((Encoding.array Encoding.node).encode (importVista pool source).1).length ≤
      20*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.array Encoding.node).encode source.nodes).length+1)^2 ∧
    ((Encoding.array Encoding.natural).encode (importVista pool source).2).length ≤
      10*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.array Encoding.node).encode source.nodes).length+1)^2 := by
  have equation : importVista pool source=source.nodes.toList.foldl importStep (pool,#[]) := by
    simp only [importVista,←Array.foldl_toList]
    rfl
  rw [equation]
  exact importFold_encoded_polynomial pool source.nodes.toList
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def messageEncoding : Encoding.Codec (Vista×Nat) := Encoding.product Encoding.vista Encoding.natural
def messageNodes (messages : List (Vista×Nat)) : Nat :=
  (messages.map (fun m=>m.1.nodes.size)).sum
theorem message_fields_length (message : Vista×Nat) :
    ((Encoding.array Encoding.node).encode message.1.nodes).length ≤
      (messageEncoding.encode message).length := by
  simp only [messageEncoding,Encoding.product,Encoding.vista,Encoding.transport,
    Encoding.array,List.length_append]
  omega
theorem message_count_bits (message : Vista×Nat) :
    message.2.size ≤ (messageEncoding.encode message).length := by
  simp only [messageEncoding,Encoding.product,List.length_append,Encoding.natural_length]
  omega
theorem message_node_count (message : Vista×Nat) :
    message.1.nodes.size ≤ (messageEncoding.encode message).length :=
  (Encoding.array_size_le_length Encoding.node message.1.nodes
    (fun node _=>Encoding.node_positive_length node)).trans (message_fields_length message)
theorem messageNodes_length (messages : List (Vista×Nat)) :
    messageNodes messages ≤ (Encoding.sequence messageEncoding messages).length := by
  induction messages with
  | nil => simp [messageNodes,Encoding.sequence]
  | cons message messages ih =>
    have head := message_node_count message
    simpa only [messageNodes,List.map_cons,List.sum_cons,Encoding.sequence,List.length_append]
      using Nat.add_le_add head ih
theorem message_count_length (messages : List (Vista×Nat)) :
    messages.length ≤ (Encoding.sequence messageEncoding messages).length := by
  induction messages with
  | nil => simp [Encoding.sequence]
  | cons message messages ih =>
    have positive : 1 ≤ (messageEncoding.encode message).length := by
      simp only [messageEncoding,Encoding.product,List.length_append,Encoding.natural_length]
      omega
    simp only [Encoding.sequence,List.length_append,List.length_cons]
    omega
theorem mergeMessages_size_le (state : MergeState) (messages : List (Vista×Nat)) :
    (messages.foldl mergeMessage state).1.size ≤ state.1.size+messageNodes messages := by
  induction messages generalizing state with
  | nil => simp [messageNodes]
  | cons message messages ih =>
    have next := importVista_size_le state.1 message.1
    have rest := ih (mergeMessage state message)
    simp only [List.foldl_cons,messageNodes,List.map_cons,List.sum_cons]
    change (messages.foldl mergeMessage (mergeMessage state message)).1.size ≤
      (importVista state.1 message.1).1.size+messageNodes messages at rest
    simp only [messageNodes] at rest
    omega
theorem mergeMessages_payload_bound (state : MergeState) (messages : List (Vista×Nat))
    (width : Nat) (capacity : state.1.size+messageNodes messages ≤ width) :
    (Encoding.sequence Encoding.node (messages.foldl mergeMessage state).1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+
        (4*width+6)*(Encoding.sequence messageEncoding messages).length ∧
    (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural)
      (messages.foldl mergeMessage state).2).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) state.2).length+
        messages.length*(2*width+2)+2*(Encoding.sequence messageEncoding messages).length := by
  induction messages generalizing state with
  | nil => simp [Encoding.sequence]
  | cons message messages ih =>
    let imported := importVista state.1 message.1
    have importEq : imported=message.1.nodes.toList.foldl importStep (state.1,#[]) := by
      simp only [imported,importVista,←Array.foldl_toList]
      rfl
    have capacityHead : state.1.size+message.1.nodes.size ≤ width := by
      simp only [messageNodes,List.map_cons,List.sum_cons] at capacity
      omega
    have payload := importFold_payload_bound message.1.nodes.toList (state.1,#[]) width
      (by simpa using capacityHead) (by simp)
    rw [←importEq] at payload
    have nextSize := importVista_size_le state.1 message.1
    have capacityNext : (mergeMessage state message).1.size+messageNodes messages ≤ width := by
      change imported.1.size+messageNodes messages ≤ width
      simp only [messageNodes,List.map_cons,List.sum_cons] at capacity
      dsimp only [imported,messageNodes]
      omega
    obtain ⟨poolTail,edgeTail⟩ := ih (mergeMessage state message) capacityNext
    have bits := message_fields_length message
    have count := message_node_count message
    have nodeBits : (Encoding.sequence Encoding.node message.1.nodes.toList).length ≤
        (messageEncoding.encode message).length := by
      simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append] at bits
      omega
    have body : (Encoding.sequence Encoding.node message.1.nodes.toList).length+
        message.1.nodes.toList.length ≤ 2*(messageEncoding.encode message).length := by
      simp only [Array.length_toList]
      omega
    have scale := Nat.mul_le_mul_left (2*width+3) body
    have reference : (imported.2[message.1.bottom]?.getD 0).size ≤ width :=
      (Nat.size_le.mpr Nat.lt_two_pow_self).trans (payload.2 message.1.bottom)
    have add := addCount_encoded_length (imported.2[message.1.bottom]?.getD 0) message.2 state.2
    have amount := message_count_bits message
    change (Encoding.sequence Encoding.node (messages.foldl mergeMessage
      (mergeMessage state message)).1.toList).length ≤
      (Encoding.sequence Encoding.node imported.1.toList).length+
        (4*width+6)*(Encoding.sequence messageEncoding messages).length at poolTail
    change (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural)
      (messages.foldl mergeMessage (mergeMessage state message)).2).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural)
        (addCount (imported.2[message.1.bottom]?.getD 0) message.2 state.2)).length+
      messages.length*(2*width+2)+2*(Encoding.sequence messageEncoding messages).length at edgeTail
    simp only [List.foldl_cons,Encoding.sequence,List.length_append,List.length_cons]
    constructor
    · nlinarith only [poolTail,payload.1,scale]
    · nlinarith only [edgeTail,add,reference,amount]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem mergeMessages_edges_length (state : MergeState) (messages : List (Vista×Nat)) :
    (messages.foldl mergeMessage state).2.length ≤ state.2.length+messages.length := by
  induction messages generalizing state with
  | nil => simp
  | cons message messages ih =>
    have next := addCount_length_le ((importVista state.1 message.1).2[message.1.bottom]?.getD 0)
      message.2 state.2
    have rest := ih (mergeMessage state message)
    simp only [List.foldl_cons,List.length_cons]
    change (messages.foldl mergeMessage (mergeMessage state message)).2.length ≤
      (addCount ((importVista state.1 message.1).2[message.1.bottom]?.getD 0)
        message.2 state.2).length+messages.length at rest
    omega
theorem mergeMessages_encoded_polynomial (state : MergeState) (messages : List (Vista×Nat)) :
    let K := ((Encoding.array Encoding.node).encode state.1).length+
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode state.2).length+
      (Encoding.sequence messageEncoding messages).length+1
    ((Encoding.array Encoding.node).encode (messages.foldl mergeMessage state).1).length ≤ 20*K^2 ∧
    ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode
      (messages.foldl mergeMessage state).2).length ≤ 20*K^2 := by
  let P := ((Encoding.array Encoding.node).encode state.1).length
  let E := ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode state.2).length
  let S := (Encoding.sequence messageEncoding messages).length
  let K := P+E+S+1
  let width := state.1.size+messageNodes messages
  let result := messages.foldl mergeMessage state
  have initialCount : state.1.size ≤ P := Encoding.array_size_le_length _ _
    (fun node _=>Encoding.node_positive_length node)
  have nodes := messageNodes_length messages
  have count := message_count_length messages
  have widthBound : width≤ K := by dsimp only [width,K,P,E,S] at *;omega
  have payload := mergeMessages_payload_bound state messages width le_rfl
  have poolCount := mergeMessages_size_le state messages
  have poolHeader : result.1.size.size ≤ width :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans poolCount
  have initialPayload : (Encoding.sequence Encoding.node state.1.toList).length≤ P := by
    simp only [P,Encoding.array,Encoding.transport,Encoding.list,List.length_append]
    omega
  have edgePayload : (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) state.2).length≤ E := by
    simp only [E,Encoding.list,List.length_append]
    omega
  have initialEdgeCount := (incoming_length_le_bits state.2).trans edgePayload
  have edgeCount := mergeMessages_edges_length state messages
  change result.2.length ≤ state.2.length+messages.length at edgeCount
  have edgeHeader : result.2.length.size≤ K := by
    have header : result.2.length.size≤ result.2.length := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [K,S] at *
    omega
  have positive : 1≤ K := by dsimp only [K];omega
  have sK : S≤ K := by dsimp only [K];omega
  have pK : P≤ K := by dsimp only [K];omega
  have eK : E≤ K := by dsimp only [K];omega
  have countK : messages.length≤ K := count.trans sK
  have poolScale := Nat.mul_le_mul (show 4*width+6≤4*K+6 by omega) sK
  have edgeScale := Nat.mul_le_mul countK (show 2*width+2≤2*K+2 by omega)
  change ((Encoding.array Encoding.node).encode result.1).length≤20*K^2 ∧
    ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode result.2).length≤20*K^2
  constructor
  · rw [Encoding.array_length,←Encoding.sequence_length]
    have poolBound := payload.1
    change (Encoding.sequence Encoding.node result.1.toList).length ≤
      (Encoding.sequence Encoding.node state.1.toList).length+(4*width+6)*S at poolBound
    nlinarith only [poolHeader,widthBound,poolBound,initialPayload,poolScale,pK,positive]
  · change (Encoding.natural.encode result.2.length++
      Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) result.2).length≤20*K^2
    rw [List.length_append,Encoding.natural_length]
    have edgeBound := payload.2
    change (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) result.2).length ≤
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) state.2).length+
      messages.length*(2*width+2)+2*S at edgeBound
    nlinarith only [edgeHeader,edgeBound,edgePayload,edgeScale,eK,sK,positive]
theorem message_sequence_prefix_length (visited messages : List (Vista×Nat))
    (before : visited.IsPrefix messages) :
    (Encoding.sequence messageEncoding visited).length≤(Encoding.sequence messageEncoding messages).length := by
  obtain ⟨suffix,rfl⟩ := before
  simp only [Encoding.sequence_length,List.map_append,List.sum_append]
  omega
theorem mergeMessages_prefix_encoded_polynomial (state : MergeState)
    (visited messages : List (Vista×Nat)) (before : visited.IsPrefix messages) :
    let K := ((Encoding.array Encoding.node).encode state.1).length+
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode state.2).length+
      (Encoding.sequence messageEncoding messages).length+1
    ((Encoding.array Encoding.node).encode (visited.foldl mergeMessage state).1).length≤20*K^2 ∧
    ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode
      (visited.foldl mergeMessage state).2).length≤20*K^2 := by
  have bounded := mergeMessages_encoded_polynomial state visited
  have shorter := message_sequence_prefix_length visited messages before
  dsimp only at bounded ⊢
  have base := Nat.add_le_add_right (Nat.add_le_add_left shorter
    (((Encoding.array Encoding.node).encode state.1).length+
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode state.2).length)) 1
  have power := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
  exact ⟨bounded.1.trans power,bounded.2.trans power⟩
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Key
theorem keyBudget_linear (node : Executable.Node) :
    keyBudget node ≤ 50*((Encoding.node.encode node).length+1) := by
  have leaderBound : (Encoding.natural.encode (if node.leader then 1 else 0)).length ≤ 3 := by
    cases node.leader <;> decide
  simp only [keyBudget,Encoding.bits_length,Encoding.sequence_length,Encoding.product,
    List.length_append,Encoding.natural_length,Encoding.node_length,Encoding.nodeBits,
    NodeMap.parentNumber]
  simp only [Encoding.natural_length] at leaderBound
  omega
theorem encodeKey_executes_linear (store : Routine.Store 62) (node : Executable.Node)
    (source : store 0=Encoding.node.encode node)
    (empty : ∀ r : Fin 64,r=3 ∨ (40 ≤ r.val ∧ r.val ≤ 44) ∨ r=49 → store r=[]) :
    ∃ time ≤ 50*((store 0).length+1),
      Routine.Executes encodeKey store time
        (Function.update (Function.update store 0 []) 3 (Encoding.sequence Encoding.natural node.key)) := by
  exact ⟨keyBudget node,by rw [source];exact keyBudget_linear node,encodeKey_executes store node source empty⟩
end Counting.StackMachine.DagUpdate.Key
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Lexicographic
namespace LexState
theorem advance_valid (value : LexState) (valid : value.Valid) : value.advance.Valid := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left with
  | nil => exact valid
  | cons a left =>
    cases right with
    | nil => simp [advance,Valid]
    | cons b right =>
      cases unresolved <;> simp_all [advance,Valid]
theorem advance_finalValue (value : LexState) : value.advance.finalValue=value.finalValue := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left with
  | nil => rfl
  | cons a left =>
    cases right with
    | nil => cases unresolved <;> rfl
    | cons b right =>
      by_cases equal : a=b
      · subst b
        cases unresolved <;> simp [advance,finalValue,Executable.lexLE]
      · have order : decide (a≤ b)=decide (a<b) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        cases unresolved <;> simp [advance,finalValue,Executable.lexLE,equal,order]
theorem advance_left_length (value : LexState) : value.advance.left.length≤ value.left.length-1 := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left <;> cases right <;> simp [advance]
theorem advance_encodedLength (value : LexState) : value.advance.encodedLength≤ value.encodedLength := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left <;> cases right <;> simp [advance,encodedLength,Encoding.sequence,List.length_append]
  omega
theorem iterate_valid (value : LexState) (valid : value.Valid) (count : Nat) :
    ((advance)^[count] value).Valid := by
  induction count with
  | zero => exact valid
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    exact advance_valid _ ih
theorem iterate_finalValue (value : LexState) (count : Nat) :
    ((advance)^[count] value).finalValue=value.finalValue := by
  induction count with
  | zero => rfl
  | succ count ih => rw [Function.iterate_succ_apply',advance_finalValue,ih]
theorem iterate_left_length (value : LexState) (count : Nat) :
    ((advance)^[count] value).left.length≤ value.left.length-count := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    have next := advance_left_length ((advance)^[count] value)
    omega
theorem iterate_encodedLength (value : LexState) (count : Nat) :
    ((advance)^[count] value).encodedLength≤ value.encodedLength := by
  induction count with
  | zero => exact le_rfl
  | succ count ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_encodedLength _).trans ih
theorem finalValue_of_left_nil (value : LexState) (valid : value.Valid) (empty : value.left=[]) :
    value.finalValue=value.answer := by
  unfold finalValue
  cases h : value.unresolved with
  | false => rfl
  | true => simp [empty,Executable.lexLE,valid h]
theorem iterate_answer (value : LexState) (valid : value.Valid) (count : Nat) (enough : value.left.length≤ count) :
    ((advance)^[count] value).left=[] ∧ ((advance)^[count] value).answer=value.finalValue := by
  have bound := iterate_left_length value count
  have empty : ((advance)^[count] value).left=[] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨empty,?_⟩
  rw [←finalValue_of_left_nil _ (iterate_valid value valid count) empty,iterate_finalValue]
end LexState
end Counting.StackMachine.Lexicographic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
open Routine
theorem rowTotal_matrix (store:Store 20) (n:Nat) (graph:Simulation.RoundGraph)
    (shape:Encoding.matrixShape n graph=true) (agent:Fin n)
    (source:store 21=(Encoding.array Encoding.natural).encode (graph[agent.val]?.getD #[]))
    (work:∀r:Fin 22,r≠21 → store r=[]) :
    ∃time ≤ 2100*((store 21).length+1)^3,
      Executes rowTotal store time
        (Function.update store 19 (∑ target:Fin n,Encoding.matrixEdge graph n agent target).bits) := by
  simpa only [Encoding.matrix_row_sum n graph shape agent] using
    rowTotal_executes store (graph[agent.val]?.getD #[]) source work
end Counting.StackMachine.NetworkVista
end


