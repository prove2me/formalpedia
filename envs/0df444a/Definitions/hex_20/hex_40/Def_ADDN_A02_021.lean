-- Prove2me | Definitions.hex_20.hex_40.Def_ADDN_A02_021
-- name    : ADDN_A02_021
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:41:35.754333+00:00
-- url     : https://prove2.me/theorems/2040e686-1760-5d33-aa35-bed8aa1af483
-- title:
--   ADDN library part A02_021
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.PropagationValueBounds`, `Counting.PropagationEncodingBounds`, `Counting.PropagationFoldBounds`, `Counting.StackAuditBalanceInputRead`, `Counting.StackAuditBalanceInput`, `Counting.StackAuditBalancePrepareRounds`, `Counting.StackRealizabilityDemandFields`, `Counting.StackRealizabilityDemandEdge`, `Counting.StackRealizabilityDemandSpec`, `Counting.StackRealizabilityDemandEdgeLoop`, `Counting.StackRealizabilityLevelFields`, `Counting.StackRealizabilityLevelItem`, `Counting.StackRealizabilityLevelSpec`, `Counting.StackDagAddCountEmit`, `Counting.StackEncodingListAppend`, `Counting.StackEncodingListAppendBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_000`, `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_Q01_02`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_56.hex_e6.Def_ADDN_A01_000
import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem children_length_le_size (vista : Vista) (parent level : Nat) :
    (children vista parent level).length ≤ vista.nodes.size := by
  apply (List.length_filter_le _ _).trans
  simpa only [levelNodes,List.length_range] using
    List.length_filter_le (fun i=>(vista.node i).level==level) (List.range vista.nodes.size)
private theorem bounded_map_sum (indices : List Nat) (value : Nat→Nat) (bound : Nat)
    (bounded : ∀ i∈indices,value i ≤ bound) :
    (indices.map value).sum ≤ indices.length*bound := by
  induction indices with
  | nil=>simp
  | cons i rest ih=>
    have first:=bounded i (by simp)
    have tail:=ih (fun j member=>bounded j (by simp [member]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith only [first,tail]
theorem updateNodes_value_bound (vista : Vista) (r : Nat) (nodes : List Nat) (weights : Array Nat)
    (size : weights.size=vista.nodes.size) (distinct : nodes.Nodup)
    (atLevel : ∀ i∈nodes,i∈levelNodes vista r) (M : Nat)
    (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (updateNodes vista r nodes weights)[index]?.getD 0 ≤ M*(vista.nodes.size+1) := by
  by_cases present : index∈nodes
  · rw [updateNodes_entry vista r nodes weights size distinct atLevel index present]
    have summands:=bounded_map_sum (children vista index (r+1)) (fun i=>weights[i]?.getD 0) M
      (fun i _=>bounded i)
    have count:=children_length_le_size vista index (r+1)
    have scaled:=Nat.mul_le_mul_right M count
    nlinarith only [summands,scaled,Nat.zero_le M]
  · rw [updateNodes_unchanged vista r nodes weights index present]
    have old:=bounded index
    nlinarith only [old,Nat.zero_le (M*vista.nodes.size)]
theorem propagateLevel_value_bound (vista : Vista) (weights : Array Nat) (r M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (propagateLevel vista weights r)[index]?.getD 0 ≤ M*(vista.nodes.size+1) :=
  updateNodes_value_bound vista r (levelNodes vista r) weights size (levelNodes_nodup vista r)
    (fun _ member=>member) M bounded index
theorem propagateDown_value_bound (vista : Vista) (weights : Array Nat) (rounds M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (propagateDown vista rounds weights)[index]?.getD 0 ≤ M*(vista.nodes.size+1)^rounds := by
  induction rounds generalizing weights M with
  | zero=>simpa [propagateDown] using bounded index
  | succ rounds ih=>
    rw [propagateDown_succ]
    have next:=ih (propagateLevel vista weights rounds) (M*(vista.nodes.size+1))
      ((propagateLevel_size vista rounds weights).trans size)
      (propagateLevel_value_bound vista weights rounds M size bounded)
    convert next using 1
    ring
theorem propagateDown_size_bound (vista : Vista) (weights : Array Nat) (rounds M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    ((propagateDown vista rounds weights)[index]?.getD 0).size ≤
      M.size+rounds*(vista.nodes.size+1).size := by
  have value:=propagateDown_value_bound vista weights rounds M size bounded index
  have positive : 0<(vista.nodes.size+1)^rounds := pow_pos (by omega) _
  have power : (vista.nodes.size+1)^rounds ≤ (2^(vista.nodes.size+1).size)^rounds :=
    Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_size_self (vista.nodes.size+1))) _
  have high : M*(vista.nodes.size+1)^rounds < 2^(M.size+rounds*(vista.nodes.size+1).size) := by
    calc
      _ < 2^M.size*(vista.nodes.size+1)^rounds := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self M) positive
      _ ≤ 2^M.size*(2^(vista.nodes.size+1).size)^rounds := Nat.mul_le_mul_left _ power
      _ = _ := by rw [←pow_mul,←pow_add];congr 1;ring
  exact Nat.size_le.mpr (value.trans_lt high)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem naturalArray_entry_size_le (values : Array Nat) (index : Nat) :
    (values[index]?.getD 0).size ≤ ((array natural).encode values).length := by
  by_cases inside : index<values.size
  · have member : values[index]∈values.toList := Array.mem_toList_iff.mpr (Array.getElem_mem inside)
    have bound:=array_member_length_le natural values values[index] member
    simp only [natural_length] at bound
    simp only [Array.getElem?_eq_getElem inside,Option.getD_some]
    omega
  · simp [Array.getElem?_eq_none (Nat.le_of_not_lt inside)]
theorem naturalArray_length_le_bitWidth (values : Array Nat) (bitWidth : Nat)
    (bounded : ∀ value∈values.toList,value.size ≤ bitWidth) :
    ((array natural).encode values).length ≤
      2*values.size.size+1+values.size*(2*bitWidth+1) := by
  have sumBound:=List.sum_le_sum (l:=values.toList) (f:=fun value=>(natural.encode value).length)
    (g:=fun _=>2*bitWidth+1) (by intro value member;rw [natural_length];have := bounded value member;omega)
  simp only [List.map_const',List.sum_replicate,Array.length_toList,smul_eq_mul] at sumBound
  rw [array_length]
  omega
end Counting.Encoding
namespace Counting.Executable
theorem propagateDown_input_bit_bound (vista : Vista) (weights : Array Nat) (rounds : Nat)
    (size : weights.size=vista.nodes.size) (index : Nat) :
    ((propagateDown vista rounds weights)[index]?.getD 0).size ≤
      ((Encoding.array Encoding.natural).encode weights).length+1+rounds*(vista.nodes.size+1).size := by
  let L:=((Encoding.array Encoding.natural).encode weights).length
  have bounded (i : Nat) : weights[i]?.getD 0 ≤ 2^L :=
    Nat.le_of_lt (Nat.size_le.mp (Encoding.naturalArray_entry_size_le weights i))
  have result:=propagateDown_size_bound vista weights rounds (2^L) size bounded index
  simpa only [Nat.size_pow,L] using result
theorem propagateDown_encoded_length (vista : Vista) (weights : Array Nat) (rounds : Nat)
    (size : weights.size=vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (propagateDown vista rounds weights)).length ≤
      2*vista.nodes.size.size+1+vista.nodes.size*
        (2*(((Encoding.array Encoding.natural).encode weights).length+1+
          rounds*(vista.nodes.size+1).size)+1) := by
  have result:=Encoding.naturalArray_length_le_bitWidth (propagateDown vista rounds weights)
    (((Encoding.array Encoding.natural).encode weights).length+1+rounds*(vista.nodes.size+1).size) (by
      intro value member
      obtain ⟨index,inside,same⟩:=List.mem_iff_getElem.mp member
      have bound:=propagateDown_input_bit_bound vista weights rounds size index
      have inArray : index<(propagateDown vista rounds weights).size := by simpa using inside
      simpa [Array.getElem?_eq_getElem inArray,←same] using bound)
  simpa only [propagateDown_size,size] using result
theorem propagateDown_encoded_polynomial (vista : Vista) (weights : Array Nat) (rounds : Nat)
    (size : weights.size=vista.nodes.size) (depth : rounds ≤ vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (propagateDown vista rounds weights)).length ≤
      5*(((Encoding.array Encoding.natural).encode weights).length+1)^3 := by
  let L:=((Encoding.array Encoding.natural).encode weights).length
  have count:=Encoding.array_size_le_length Encoding.natural weights
    (by intro value _;rw [Encoding.natural_length];omega)
  change weights.size ≤ L at count
  rw [size] at count
  have sizeN : vista.nodes.size.size ≤ vista.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have sizeNext : (vista.nodes.size+1).size ≤ vista.nodes.size+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have product:=Nat.mul_le_mul (depth.trans count) (show (vista.nodes.size+1).size ≤ L+1 by omega)
  have width : L+1+rounds*(vista.nodes.size+1).size ≤ (L+1)^2 := by nlinarith only [product]
  have payload:=Nat.mul_le_mul count (Nat.add_le_add_right (Nat.mul_le_mul_left 2 width) 1)
  have result:=propagateDown_encoded_length vista weights rounds size
  change _ ≤ 2*vista.nodes.size.size+1+vista.nodes.size*(2*(L+1+rounds*(vista.nodes.size+1).size)+1) at result
  change _ ≤ 5*(L+1)^3
  nlinarith only [result,payload,sizeN,count,Nat.zero_le L]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
@[simp] theorem propagateLevels_size (vista : Vista) (weights : Array Nat) (levels : List Nat) :
    (levels.foldl (propagateLevel vista) weights).size=weights.size := by
  induction levels generalizing weights with
  | nil => rfl
  | cons level levels ih => simp only [List.foldl_cons,ih,propagateLevel_size]
theorem propagateLevels_value_bound (vista : Vista) (weights : Array Nat) (levels : List Nat) (M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,weights[i]?.getD 0 ≤ M) (index : Nat) :
    (levels.foldl (propagateLevel vista) weights)[index]?.getD 0 ≤
      M*(vista.nodes.size+1)^levels.length := by
  induction levels generalizing weights M with
  | nil => simpa using bounded index
  | cons level levels ih =>
    rw [List.foldl_cons]
    have next:=ih (propagateLevel vista weights level) (M*(vista.nodes.size+1))
      ((propagateLevel_size vista level weights).trans size)
      (propagateLevel_value_bound vista weights level M size bounded)
    simpa only [List.length_cons,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using next
theorem propagateLevels_size_bound (vista : Vista) (weights : Array Nat) (levels : List Nat) (M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,weights[i]?.getD 0 ≤ M) (index : Nat) :
    ((levels.foldl (propagateLevel vista) weights)[index]?.getD 0).size ≤
      M.size+levels.length*(vista.nodes.size+1).size := by
  have value:=propagateLevels_value_bound vista weights levels M size bounded index
  have positive : 0<(vista.nodes.size+1)^levels.length := pow_pos (by omega) _
  have power : (vista.nodes.size+1)^levels.length ≤
      (2^(vista.nodes.size+1).size)^levels.length :=
    Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_size_self (vista.nodes.size+1))) _
  have high : M*(vista.nodes.size+1)^levels.length <
      2^(M.size+levels.length*(vista.nodes.size+1).size) := by
    calc
      _ < 2^M.size*(vista.nodes.size+1)^levels.length :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self M) positive
      _ ≤ 2^M.size*(2^(vista.nodes.size+1).size)^levels.length := Nat.mul_le_mul_left _ power
      _ = _ := by rw [←pow_mul,←pow_add];congr 1;ring
  exact Nat.size_le.mpr (value.trans_lt high)
theorem propagateLevels_input_bit_bound (vista : Vista) (weights : Array Nat) (levels : List Nat)
    (size : weights.size=vista.nodes.size) (index : Nat) :
    ((levels.foldl (propagateLevel vista) weights)[index]?.getD 0).size ≤
      ((Encoding.array Encoding.natural).encode weights).length+1+
        levels.length*(vista.nodes.size+1).size := by
  let L:=((Encoding.array Encoding.natural).encode weights).length
  have bounded (i : Nat) : weights[i]?.getD 0 ≤ 2^L :=
    Nat.le_of_lt (Nat.size_le.mp (Encoding.naturalArray_entry_size_le weights i))
  have result:=propagateLevels_size_bound vista weights levels (2^L) size bounded index
  simpa only [Nat.size_pow,L] using result
theorem propagateLevels_encoded_length (vista : Vista) (weights : Array Nat) (levels : List Nat)
    (size : weights.size=vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (levels.foldl (propagateLevel vista) weights)).length ≤
      2*vista.nodes.size.size+1+vista.nodes.size*
        (2*(((Encoding.array Encoding.natural).encode weights).length+1+
          levels.length*(vista.nodes.size+1).size)+1) := by
  have result:=Encoding.naturalArray_length_le_bitWidth (levels.foldl (propagateLevel vista) weights)
    (((Encoding.array Encoding.natural).encode weights).length+1+
      levels.length*(vista.nodes.size+1).size) (by
      intro value member
      obtain ⟨index,inside,same⟩:=List.mem_iff_getElem.mp member
      have bound:=propagateLevels_input_bit_bound vista weights levels size index
      have inArray : index<(levels.foldl (propagateLevel vista) weights).size := by simpa using inside
      simpa [Array.getElem?_eq_getElem inArray,←same] using bound)
  simpa only [propagateLevels_size,size] using result
theorem propagateLevels_encoded_polynomial (vista : Vista) (weights : Array Nat) (levels : List Nat)
    (size : weights.size=vista.nodes.size) (countLevels : levels.length ≤ vista.nodes.size) :
    ((Encoding.array Encoding.natural).encode (levels.foldl (propagateLevel vista) weights)).length ≤
      5*(((Encoding.array Encoding.natural).encode weights).length+1)^3 := by
  let L:=((Encoding.array Encoding.natural).encode weights).length
  have count:=Encoding.array_size_le_length Encoding.natural weights
    (by intro value _;rw [Encoding.natural_length];omega)
  change weights.size ≤ L at count
  rw [size] at count
  have sizeN : vista.nodes.size.size ≤ vista.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have sizeNext : (vista.nodes.size+1).size ≤ vista.nodes.size+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have product:=Nat.mul_le_mul (countLevels.trans count)
    (show (vista.nodes.size+1).size ≤ L+1 by omega)
  have width : L+1+levels.length*(vista.nodes.size+1).size ≤ (L+1)^2 := by nlinarith only [product]
  have payload:=Nat.mul_le_mul count (Nat.add_le_add_right (Nat.mul_le_mul_left 2 width) 1)
  have result:=propagateLevels_encoded_length vista weights levels size
  change _ ≤ 2*vista.nodes.size.size+1+
    vista.nodes.size*(2*(L+1+levels.length*(vista.nodes.size+1).size)+1) at result
  change _ ≤ 5*(L+1)^3
  nlinarith only [result,payload,sizeN,count,Nat.zero_le L]
end Counting.Executable
end
section
namespace Counting.StackMachine.AuditBalance
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev balanceInputWord := AuditPropagation.propagationInputWord
def balanceInputFile (input anchor code weights : List Bool) : Store 48 :=
  fun r=>if r=0 then input else if r=36 then anchor else if r=34 then code
    else if r=35 then weights else []
abbrev readBalanceInput : Routine 48 := sequence (ofProgram (unframeProgram 47 0 36 47))
  (sequence (ofProgram (unframeProgram 47 0 34 47)) (move 47 0 35 47))
theorem readBalanceInput_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) :
    ∃ time ≤ 100*((balanceInputWord anchor vista weights).length+1)^2,
      Executes readBalanceInput
        (balanceInputFile (balanceInputWord anchor vista weights) [] [] []) time
        (balanceInputFile [] anchor.bits (Encoding.vista.encode vista)
          ((Encoding.array Encoding.natural).encode weights)) := by
  let code:=Encoding.vista.encode vista
  let values:=(Encoding.array Encoding.natural).encode weights
  let initial:=balanceInputFile (balanceInputWord anchor vista weights) [] [] []
  let first:=balanceInputFile (Encoding.frame code++values) anchor.bits [] []
  have a:=unframe_canonical_executes 47 (0:Fin 50) 36 47 (by decide) (by decide) (by decide)
    initial anchor.bits (Encoding.frame code++values) rfl rfl
  have aResult : Function.update (Function.update initial 0 (Encoding.frame code++values)) 36
      (anchor.bits++initial 36)=first := by
    funext r;fin_cases r <;> simp [initial,first,balanceInputFile]
  rw [aResult] at a
  let second:=balanceInputFile values anchor.bits code []
  have b:=unframe_canonical_executes 47 (0:Fin 50) 34 47 (by decide) (by decide) (by decide)
    first code values rfl rfl
  have bResult : Function.update (Function.update first 0 values) 34 (code++first 34)=second := by
    funext r;fin_cases r <;> simp [first,second,balanceInputFile]
  rw [bResult] at b
  have c:=move_executes 47 (0:Fin 50) 35 47 (by decide) (by decide) (by decide) second rfl
  have cResult : Function.update (Function.update second 35 (second 0++second 35)) 0 []=
      balanceInputFile [] anchor.bits code values := by
    funext r;fin_cases r <;> simp [second,balanceInputFile]
  rw [cResult] at c
  change Executes _ second (6*values.length+4) _ at c
  have inputLength : (balanceInputWord anchor vista weights).length=
      2*anchor.size+1+(2*code.length+1)+values.length := by
    simp only [balanceInputWord,AuditPropagation.propagationInputWord,
      AuditPropagation.propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.natural_length,Encoding.frame_length,code,values]
    omega
  have linear : (balanceInputWord anchor vista weights).length+1 ≤
      ((balanceInputWord anchor vista weights).length+1)^2 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  simp only [Encoding.bits_length]
  omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def balanceHeaderRoles : FullListWorkspace 33 :=
  ⟨![42,1,2,3,49,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
def balanceSetupFile (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) : Store 48 :=
  Function.update (Function.update (Function.update
    (balanceInputFile [] anchor.bits (Encoding.vista.encode vista)
      ((Encoding.array Encoding.natural).encode weights)) 1 [true]) 42
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
    49 (List.replicate vista.nodes.size true)
abbrev setupBalanceInput : Routine 48 := sequence (pushBit 1 true)
  (sequence (ofProgram (ListPrograms.copyProgram 47 34 42 47))
    (readListHeader 33 balanceHeaderRoles))
theorem setupBalanceInput_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) :
    ∃ time ≤ 2000*((Encoding.vista.encode vista).length+1)^3,
      Executes setupBalanceInput
        (balanceInputFile [] anchor.bits (Encoding.vista.encode vista)
          ((Encoding.array Encoding.natural).encode weights)) time
        (balanceSetupFile anchor vista weights) := by
  let parsed:=balanceInputFile [] anchor.bits (Encoding.vista.encode vista)
    ((Encoding.array Encoding.natural).encode weights)
  let flagged:=Function.update parsed 1 [true]
  have a:=pushBit_executes (1:Fin 50) true parsed
  change Executes _ parsed 1 flagged at a
  have b:=copy_executes 47 (34:Fin 50) 42 47 (by decide) (by decide) (by decide) flagged
    (by simp [flagged,parsed,balanceInputFile])
  have source : flagged 34=Encoding.vista.encode vista := by simp [flagged,parsed,balanceInputFile]
  have target : flagged 42=[] := by simp [flagged,parsed,balanceInputFile]
  rw [source,target,List.append_nil] at b
  let copied:=Function.update flagged 42 (Encoding.vista.encode vista)
  obtain ⟨headerTime,headerBound,c⟩:=readListHeader_canonical 33 balanceHeaderRoles copied true []
    (by simp [copied,flagged,balanceHeaderRoles])
    (by intro i member;fin_cases i <;> simp_all [copied,flagged,parsed,balanceInputFile,balanceHeaderRoles])
    Encoding.node (by intro node;have positive:=Encoding.node_positive_length node;omega)
    vista.nodes.toList (Encoding.natural.encode vista.bottom)
    (by simp only [copied,balanceHeaderRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
      Function.update_self];rfl)
  have result : Function.update (Function.update copied (balanceHeaderRoles 0)
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
      (balanceHeaderRoles 4) (List.replicate vista.nodes.toList.length true)=balanceSetupFile anchor vista weights := by
    simp [copied,flagged,parsed,balanceSetupFile,balanceHeaderRoles]
  rw [result] at c
  change headerTime ≤ 1820*((Encoding.vista.encode vista).length+1)^3 at headerBound
  have linear : (Encoding.vista.encode vista).length+1 ≤
      ((Encoding.vista.encode vista).length+1)^3 := Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
abbrev prepareBalanceInput : Routine 48 := sequence readBalanceInput setupBalanceInput
theorem prepareBalanceInput_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) :
    ∃ time ≤ 3000*((balanceInputWord anchor vista weights).length+1)^3,
      Executes prepareBalanceInput
        (balanceInputFile (balanceInputWord anchor vista weights) [] [] []) time
        (balanceSetupFile anchor vista weights) := by
  obtain ⟨readTime,readBound,a⟩:=readBalanceInput_executes anchor vista weights
  obtain ⟨setupTime,setupBound,b⟩:=setupBalanceInput_executes anchor vista weights
  have codeSize : (Encoding.vista.encode vista).length+1 ≤
      (balanceInputWord anchor vista weights).length+1 := by
    simp only [balanceInputWord,AuditPropagation.propagationInputWord,
      AuditPropagation.propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.frame_length]
    omega
  have setupRaised:=setupBound.trans (Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left codeSize 3))
  have readRaised:=readBound.trans (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_right (by omega) (by decide : 2≤3)))
  have one : 1 ≤ ((balanceInputWord anchor vista weights).length+1)^3 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def balanceRoundRoles : CountWorkspace 39 :=
  ⟨![2,48,3,4,5,6,7,8,9,10,13],by decide⟩
abbrev prepareBalanceRounds : Routine 48 := sequence (ofProgram (ListPrograms.copyProgram 47 36 0 47))
  (sequence (frameRoutine 47 0 2 47)
    (sequence (ofProgram (ListPrograms.copyProgram 47 49 13 47))
      (sequence (boundedCount 39 balanceRoundRoles)
        (sequence (clear 2) (sequence (clear 7) (sequence (clear 36)
          (sequence (discardBit 48) (pushBit 22 true))))))))
theorem prepareBalanceRounds_executes (store : Store 48) (anchor n : Nat)
    (anchorAt : store 36=anchor.bits) (countAt : store 49=List.replicate n true)
    (empty : ∀ i : Fin 50,i∈({0,2,3,4,5,6,7,8,9,10,13,22,48,47}:Finset (Fin 50)) → store i=[]) :
    ∃ time ≤ 1200*(n+anchor.size+1)^3,
      Executes prepareBalanceRounds store time
        (Function.update (Function.update (Function.update store 36 []) 48
          (List.replicate (min anchor n-1) true)) 22 [true]) := by
  have a:=copy_executes 47 (36:Fin 50) 0 47 (by decide) (by decide) (by decide) store
    (empty _ (by decide))
  rw [anchorAt,empty 0 (by decide),List.append_nil] at a
  let copied:=Function.update store 0 anchor.bits
  have b:=frame_executes_updates 47 (0:Fin 50) 2 47 (by decide) (by decide) (by decide) copied
    (by simp [copied,empty 47 (by decide)])
  let framed:=Function.update store 2 (Encoding.natural.encode anchor)
  have bResult : Function.update (Function.update copied 0 []) 2
      (Encoding.frame (copied 0)++copied 2)=framed := by
    funext r
    by_cases a:r=0 <;> by_cases b:r=2 <;> simp [copied,framed,a,b,empty 0 (by decide),empty 2 (by decide),Encoding.natural]
  rw [bResult] at b
  change Executes _ copied (5*anchor.bits.length+4) framed at b
  have c:=copy_executes 47 (49:Fin 50) 13 47 (by decide) (by decide) (by decide) framed
    (by simp [framed,empty 47 (by decide)])
  have source : framed 49=List.replicate n true := by simp [framed,countAt]
  have target : framed 13=[] := by simp [framed,empty 13 (by decide)]
  rw [source,target,List.append_nil,List.length_replicate] at c
  let ready:=Function.update framed 13 (List.replicate n true)
  obtain ⟨time,bound,d⟩:=boundedNatural_executes 39 balanceRoundRoles ready anchor
    (by simp [ready,framed,balanceRoundRoles])
    (by simp [ready,framed,balanceRoundRoles,empty 48 (by decide)])
    (by intro i member;fin_cases i <;> simp_all [ready,framed,balanceRoundRoles])
  let counted:=Function.update (Function.update framed 48 (List.replicate (min anchor n) true)) 7
    [decide (anchor≤ n)]
  have dResult : boundedNaturalResult 39 balanceRoundRoles ready anchor=counted := by
    funext r
    by_cases a:r=13 <;> by_cases b:r=48 <;> by_cases c:r=7 <;>
      simp [boundedNaturalResult,balanceRoundRoles,ready,framed,counted,a,b,c,
        empty 13 (by decide),empty 7 (by decide)]
  rw [dResult] at d
  have e:=clear_executes (2:Fin 50) counted
  let cleared:=Function.update (Function.update store 48 (List.replicate (min anchor n) true)) 7
    [decide (anchor≤ n)]
  have eResult : Function.update counted 2 []=cleared := by
    funext r
    by_cases a:r=2 <;> by_cases b:r=48 <;> by_cases c:r=7 <;>
      simp [counted,framed,cleared,a,b,c,empty 2 (by decide)]
  rw [eResult] at e
  change Executes _ counted ((Encoding.natural.encode anchor).length+1) cleared at e
  have f:=clear_executes (7:Fin 50) cleared
  let unflagged:=Function.update store 48 (List.replicate (min anchor n) true)
  have fResult : Function.update cleared 7 []=unflagged := by
    funext r
    by_cases a:r=7 <;> by_cases b:r=48 <;> simp [cleared,unflagged,a,b,empty 7 (by decide)]
  rw [fResult] at f
  change Executes _ cleared 2 unflagged at f
  have g:=clear_executes (36:Fin 50) unflagged
  have anchorStill : unflagged 36=anchor.bits := by simp [unflagged,anchorAt]
  rw [anchorStill] at g
  let erased:=Function.update unflagged 36 []
  have h:=discardBit_executes (48:Fin 50) erased
  have tailEq : (erased 48).tail=List.replicate (min anchor n-1) true := by
    simp [erased,unflagged,List.tail_replicate]
  rw [tailEq] at h
  let decremented:=Function.update erased 48 (List.replicate (min anchor n-1) true)
  have i:=pushBit_executes (22:Fin 50) true decremented
  have levelEmpty : decremented 22=[] := by simp [decremented,erased,unflagged,empty 22 (by decide)]
  rw [levelEmpty] at i
  have result : Function.update decremented 22 [true]=
      Function.update (Function.update (Function.update store 36 []) 48
        (List.replicate (min anchor n-1) true)) 22 [true] := by
    funext r
    by_cases a:r=22 <;> by_cases b:r=36 <;> by_cases c:r=48 <;>
      simp [decremented,erased,unflagged,a,b,c]
  rw [result] at i
  change time ≤ 64*((List.replicate n true).length+(Encoding.natural.encode anchor).length+1)^3 at bound
  simp only [List.length_replicate,Encoding.natural_length] at bound
  have raised:=bound.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left
    (by omega : n+(2*anchor.size+1)+1 ≤ 2*(n+anchor.size+1)) 3))
  have linear : n+anchor.size+1 ≤ (n+anchor.size+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence (g.sequence (h.sequence i)))))))⟩
  simp only [Encoding.bits_length,Encoding.natural_length]
  nlinarith only [raised,linear,Nat.zero_le n,Nat.zero_le anchor.size]
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def demandProductRoles : Fin 22 ↪ Fin 32:=
  ⟨![24,27,28,4,5,6,7,8,9,10,11,12,13,26,0,22,2,25,29,14,15,16],by decide⟩
def demandFieldsSum : Routine 30:=mapRegisters demandProductRoles selectedProduct
def demandContribution (level target source old value count : Nat) : Nat:=
  if level=target ∧ source=old then value*count else 0
theorem demandFieldsSum_executes (store : Store 30) (level target source old value count total : Nat)
    (levelInput : store 0=level.bits) (sourceInput : store 2=source.bits)
    (targetInput : store 22=target.bits) (oldInput : store 25=old.bits)
    (weight : store 24=value.bits) (countInput : store 27=count.bits) (accumulator : store 26=total.bits)
    (work : ∀ r : Fin 32,4 ≤ r.val → r.val<17 → store r=[])
    (e28 : store 28=[]) (e29 : store 29=[]) :
    ∃ time ≤ 84000*(value.size+count.size+total.size+level.size+target.size+
        source.size+old.size+1)^3,
      Executes demandFieldsSum store time
        (Function.update store 26 (total+demandContribution level target source old value count).bits):=by
  let original : Store 20:=store ∘ demandProductRoles
  have empty (r : Fin 22) (member : (2 ≤ r.val ∧ r.val<13) ∨ 18 ≤ r.val) : original r=[]:=by
    fin_cases r
    all_goals try norm_num at member
    all_goals simp [original,demandProductRoles,work,e28,e29]
  obtain ⟨time,bound,ran⟩:=selectedProduct_executes original empty
  have first : original 0=value.bits:=by simp [original,demandProductRoles,weight]
  have second : original 1=count.bits:=by simp [original,demandProductRoles,countInput]
  have totalAt : original 13=total.bits:=by simp [original,demandProductRoles,accumulator]
  have levelAt : original 14=level.bits:=by simp [original,demandProductRoles,levelInput]
  have targetAt : original 15=target.bits:=by simp [original,demandProductRoles,targetInput]
  have parentAt : original 16=source.bits:=by simp [original,demandProductRoles,sourceInput]
  have oldAt : original 17=old.bits:=by simp [original,demandProductRoles,oldInput]
  rw [first,second,totalAt,levelAt,targetAt,parentAt,oldAt] at bound
  simp only [Encoding.bits_length] at bound
  have condition : selectedProductCondition original=decide (level=target ∧ source=old):=by
    apply Bool.eq_iff_iff.mpr
    simp only [selectedProductCondition,levelAt,targetAt,parentAt,oldAt,Encoding.bits_injective.eq_iff,
      Bool.and_eq_true,decide_eq_true_eq]
  rw [condition,first,second,totalAt,Encoding.value_bits,Encoding.value_bits,Encoding.value_bits] at ran
  have final : (if decide (level=target ∧ source=old) then
      Function.update original 13 (total+value*count).bits else original)=
      Function.update original 13 (total+demandContribution level target source old value count).bits:=by
    by_cases selected : level=target ∧ source=old
    · simp [selected,demandContribution]
    · simp [selected,demandContribution,←totalAt]
  rw [final] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedProduct demandProductRoles store _ original
    (Function.update original 13 (total+demandContribution level target source old value count).bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,demandProductRoles]
  · intro r outside
    have n26 : r≠26:=by intro same;subst r;exact outside 13 rfl
    simp [n26]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def demandEdge : Routine 30:=sequence (ofProgram (unframeProgram 29 19 2 4))
  (sequence (ofProgram (unframeProgram 29 19 27 4))
    (sequence demandFieldsSum (sequence (clear 2) (clear 27))))
def demandEdgeStore (store : Store 30) (level target source old value count total : Nat)
    (suffix : List Bool) : Store 30:=
  Function.update (Function.update store 19 suffix)
    26 (total+demandContribution level target source old value count).bits
theorem demandEdge_executes (store : Store 30) (level target source old value count total : Nat)
    (levelInput : store 0=level.bits) (targetInput : store 22=target.bits) (oldInput : store 25=old.bits)
    (weight : store 24=value.bits) (accumulator : store 26=total.bits)
    (work : ∀ r : Fin 32,4 ≤ r.val → r.val<17 → store r=[])
    (e2 : store 2=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (suffix : List Bool)
    (input : store 19=(Encoding.product Encoding.natural Encoding.natural).encode (source,count)++suffix) :
    ∃ time ≤ 85000*((store 19).length+level.size+target.size+old.size+value.size+total.size+1)^3,
      Executes demandEdge store time (demandEdgeStore store level target source old value count total suffix):=by
  let remaining:=Encoding.natural.encode count++suffix
  have firstRun:=unframe_canonical_executes 29 19 2 4 (by decide) (by decide) (by decide)
    store source.bits remaining
    (by simpa only [remaining,Encoding.product,Encoding.natural,List.append_assoc] using input)
    (work 4 (by decide) (by decide))
  rw [e2,List.append_nil] at firstRun
  let firstStore:=Function.update (Function.update store 19 remaining) 2 source.bits
  have secondRun:=unframe_canonical_executes 29 19 27 4 (by decide) (by decide) (by decide)
    firstStore count.bits suffix (by simp [firstStore,remaining,Encoding.natural])
    (by simp [firstStore,work])
  have secondEmpty : firstStore 27=[]:=by simp [firstStore,e27]
  rw [secondEmpty,List.append_nil] at secondRun
  let ready:=Function.update (Function.update firstStore 19 suffix) 27 count.bits
  have readyWork (r : Fin 32) (lo : 4 ≤ r.val) (hi : r.val<17) : ready r=[]:=by
    have n2 : r≠2:=by intro same;subst r;norm_num at lo
    have n19 : r≠19:=by intro same;subst r;norm_num at hi
    have n27 : r≠27:=by intro same;subst r;norm_num at hi
    simp [ready,firstStore,n2,n19,n27,work r lo hi]
  obtain ⟨sumTime,sumBound,sumRun⟩:=demandFieldsSum_executes ready level target source old value count total
    (by simp [ready,firstStore,levelInput]) (by simp [ready,firstStore])
    (by simp [ready,firstStore,targetInput]) (by simp [ready,firstStore,oldInput])
    (by simp [ready,firstStore,weight]) (by simp [ready]) (by simp [ready,firstStore,accumulator])
    readyWork (by simp [ready,firstStore,e28]) (by simp [ready,firstStore,e29])
  let summed:=Function.update ready 26 (total+demandContribution level target source old value count).bits
  have clearSource:=clear_executes (2:Fin 32) summed
  have sourceAt : summed 2=source.bits:=by simp [summed,ready,firstStore]
  rw [sourceAt] at clearSource
  let noSource:=Function.update summed 2 []
  have clearCount:=clear_executes (27:Fin 32) noSource
  have countAt : noSource 27=count.bits:=by simp [noSource,summed,ready]
  rw [countAt] at clearCount
  have final : Function.update noSource 27 []=demandEdgeStore store level target source old value count total suffix:=by
    funext r
    by_cases n2 : r=2 <;> by_cases n19 : r=19 <;> by_cases n26 : r=26 <;> by_cases n27 : r=27 <;>
      simp [noSource,summed,ready,firstStore,demandEdgeStore,n2,n19,n26,n27,e2,e27]
  rw [final] at clearCount
  have sizes : source.size+count.size ≤ (store 19).length:=by
    rw [input]
    simp only [Encoding.product,List.length_append,Encoding.natural_length]
    omega
  let S:=(store 19).length+level.size+target.size+old.size+value.size+total.size+1
  have sumLimit : sumTime ≤ 84000*S^3:=by
    apply sumBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
  have linear : S ≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  refine ⟨_,?_,firstRun.sequence (secondRun.sequence (sumRun.sequence (clearSource.sequence clearCount)))⟩
  simp only [Encoding.bits_length]
  change _ ≤ 85000*S^3
  dsimp only [S] at sumLimit linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def demandEdges (level target old value : Nat) : List (Nat×Nat) → Nat
  | []=>0
  | edge::edges=>demandContribution level target edge.1 old value edge.2+demandEdges level target old value edges
theorem demand_total_size (level target source old value count total : Nat) :
    (total+demandContribution level target source old value count).size ≤ total.size+value.size+count.size+1:=by
  have sum:=nat_add_size_le total (value*count)
  have product:=NaturalCall.product_bits_length value.bits count.bits
  simp only [Encoding.value_bits,Encoding.bits_length] at product
  by_cases selected : level=target ∧ source=old
  · simp only [demandContribution,if_pos selected]
    omega
  · simp only [demandContribution,if_neg selected,Nat.add_zero]
    omega
theorem demandEdges_eq_sum (level target old value : Nat) (edges : List (Nat×Nat)) :
    demandEdges level target old value edges=
      (edges.map (fun edge=>if level=target ∧ edge.1=old then value*edge.2 else 0)).sum:=by
  induction edges with
  | nil=>rfl
  | cons edge edges ih=>simp only [demandEdges,demandContribution,List.map_cons,List.sum_cons,ih]
theorem demandEdges_node (node : Executable.Node) (target old value : Nat)
    (sorted : Executable.countsSorted node.incoming=true) :
    demandEdges node.level target old value node.incoming=
      if node.level=target then value*Executable.countFrom node old else 0:=by
  rw [demandEdges_eq_sum]
  by_cases level : node.level=target
  · simp only [level,true_and,if_true]
    exact (RealizabilityVerifier.weighted_countFrom_sum node old value sorted).symm
  · simp [level]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def demandEdgeLoopStore (store : Store 30) (level target old value total : Nat)
    (edges : List (Nat×Nat)) (suffix : List Bool) : Store 30:=
  Function.update (Function.update (Function.update store 30 []) 19 suffix)
    26 (total+demandEdges level target old value edges).bits
theorem demandEdgeLoop_executes (store : Store 30) (level target old value total : Nat)
    (levelInput : store 0=level.bits) (targetInput : store 22=target.bits) (oldInput : store 25=old.bits)
    (weight : store 24=value.bits) (accumulator : store 26=total.bits)
    (work : ∀ r : Fin 32,4 ≤ r.val → r.val<17 → store r=[])
    (e2 : store 2=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 19=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix)
    (bits : List Bool) (counter : store 30=bits) (countEq : bits.length=edges.length) :
    ∃ time ≤ edges.length*(85000*((store 19).length+level.size+target.size+old.size+value.size+total.size+1+
        edges.length*value.size)^3+2)+1,
      Executes (forEach 30 demandEdge) store time
        (demandEdgeLoopStore store level target old value total edges suffix):=by
  induction edges generalizing store total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 30=[]:=counter.trans emptyBits
    have source : store 19=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (30:Fin 32) demandEdge store empty
    have final : demandEdgeLoopStore store level target old value total [] suffix=store:=by
      funext r
      by_cases r19 : r=19 <;> by_cases r26 : r=26 <;> by_cases r30 : r=30 <;>
        simp [demandEdgeLoopStore,demandEdges,r19,r26,r30,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons edge edges ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 30 bits
      let remaining:=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix
      have consumedWork (r : Fin 32) (lo : 4 ≤ r.val) (hi : r.val<17) : consumed r=[]:=by
        have n30 : r≠30:=by intro same;subst r;norm_num at hi
        simp [consumed,n30,work r lo hi]
      have headInput : consumed 19=(Encoding.product Encoding.natural Encoding.natural).encode edge++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (19:Fin 32)≠30),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=demandEdge_executes consumed
        level target edge.1 old value edge.2 total
        (by simp [consumed,levelInput]) (by simp [consumed,targetInput]) (by simp [consumed,oldInput])
        (by simp [consumed,weight]) (by simp [consumed,accumulator]) consumedWork
        (by simp [consumed,e2]) (by simp [consumed,e27]) (by simp [consumed,e28])
        (by simp [consumed,e29]) remaining headInput
      let middle:=demandEdgeStore consumed level target edge.1 old value edge.2 total remaining
      let nextTotal:=total+demandContribution level target edge.1 old value edge.2
      have middleWork (r : Fin 32) (lo : 4 ≤ r.val) (hi : r.val<17) : middle r=[]:=by
        have n19 : r≠19:=by intro same;subst r;norm_num at hi
        have n26 : r≠26:=by intro same;subst r;norm_num at hi
        simp [middle,demandEdgeStore,n19,n26,consumedWork r lo hi]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextTotal
        (by simp [middle,demandEdgeStore,consumed,levelInput])
        (by simp [middle,demandEdgeStore,consumed,targetInput])
        (by simp [middle,demandEdgeStore,consumed,oldInput])
        (by simp [middle,demandEdgeStore,consumed,weight])
        (by simp [middle,demandEdgeStore,nextTotal]) middleWork
        (by simp [middle,demandEdgeStore,consumed,e2]) (by simp [middle,demandEdgeStore,consumed,e27])
        (by simp [middle,demandEdgeStore,consumed,e28]) (by simp [middle,demandEdgeStore,consumed,e29])
        (by simp [middle,demandEdgeStore,remaining]) bits
        (by simp [middle,demandEdgeStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (30:Fin 32) demandEdge store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : demandEdgeLoopStore middle level target old value nextTotal edges suffix=
          demandEdgeLoopStore store level target old value total (edge::edges) suffix:=by
        funext r
        by_cases r19 : r=19 <;> by_cases r26 : r=26 <;> by_cases r30 : r=30 <;>
          simp [demandEdgeLoopStore,demandEdges,middle,demandEdgeStore,consumed,nextTotal,r19,r26,r30,Nat.add_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 19=store 19:=by simp [consumed]
        rw [inputSame] at bodyBound
        have sourceSize : (middle 19).length+nextTotal.size ≤ (store 19).length+total.size+value.size:=by
          have sizeBound:=demand_total_size level target edge.1 old value edge.2 total
          rw [input]
          simp only [middle,demandEdgeStore,Function.update_of_ne (by decide : (19:Fin 32)≠26),Function.update_self]
          simp only [remaining,Encoding.sequence,Encoding.product,List.length_append,Encoding.natural_length]
          dsimp only [nextTotal]
          omega
        let base:=(store 19).length+level.size+target.size+old.size+value.size+total.size+1+
          (edge::edges).length*value.size
        have bodyLimit : bodyTime ≤ 85000*base^3:=by
          apply bodyBound.trans
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [base];omega) 3)
        have tailLimit : tailTime ≤ edges.length*(85000*base^3+2)+1:=by
          apply tailBound.trans
          have totalSize : (middle 19).length+level.size+target.size+old.size+value.size+nextTotal.size+1+
              edges.length*value.size ≤ base:=by
            dsimp only [base]
            simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
            omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left totalSize 3)) 2)) 1
        change bodyTime+2+tailTime ≤ (edge::edges).length*(85000*base^3+2)+1
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def levelSelectedRoles : Fin 10 ↪ Fin 27:=⟨![0,22,2,25,24,21,26,4,5,6],by decide⟩
def levelFieldsSum : Routine 25:=mapRegisters levelSelectedRoles selectedSum
def levelContribution (node : Executable.Node) (target value : Nat) : Nat:=
  if node.level=target then value else 0
theorem levelFieldsSum_executes (store : Store 25) (node : Executable.Node)
    (target value total : Nat)
    (level : store 0=node.level.bits) (leftEmpty : store 2=[])
    (targetInput : store 22=target.bits) (rightEmpty : store 25=[])
    (weight : store 24=value.bits) (accumulator : store 21=total.bits)
    (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e26 : store 26=[]) :
    ∃ time ≤ 60*(node.level.size+target.size+
        value.size+total.size+1),
      Executes levelFieldsSum store time
        (Function.update store 21 (total+levelContribution node target value).bits):=by
  let original : Store 8:=store ∘ levelSelectedRoles
  have empty (r : Fin 10) (large : 6 ≤ r.val) : original r=[]:=by
    fin_cases r
    all_goals try norm_num at large
    all_goals simp [original,levelSelectedRoles,e4,e5,e6,e26]
  obtain ⟨time,bound,ran⟩:=selectedSum_executes original empty
  have first : original 0=node.level.bits:=by simp [original,levelSelectedRoles,level]
  have second : original 1=target.bits:=by simp [original,levelSelectedRoles,targetInput]
  have third : original 2=(0:Nat).bits:=by simp [original,levelSelectedRoles,leftEmpty]
  have fourth : original 3=(0:Nat).bits:=by simp [original,levelSelectedRoles,rightEmpty]
  have fifth : original 4=value.bits:=by simp [original,levelSelectedRoles,weight]
  have sixth : original 5=total.bits:=by simp [original,levelSelectedRoles,accumulator]
  rw [first,second,third,fourth,fifth,sixth] at bound
  simp only [Encoding.bits_length,Nat.size_zero,Nat.add_zero] at bound
  have condition:=selectedSumCondition_naturals original node.level target 0 0 first second third fourth
  simp only [and_true] at condition
  rw [condition,fifth,sixth,Encoding.value_bits,Encoding.value_bits] at ran
  have final : (if decide (node.level=target) then
      Function.update original 5 (total+value).bits else original)=
      Function.update original 5 (total+levelContribution node target value).bits:=by
    by_cases selected : node.level=target
    · simp [selected,levelContribution]
    · simp [selected,levelContribution,←sixth]
  rw [final] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedSum levelSelectedRoles store _ original
    (Function.update original 5 (total+levelContribution node target value).bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,levelSelectedRoles]
  · intro r outside
    have n21 : r≠21:=by intro same;subst r;exact outside 5 rfl
    simp [n21]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def levelMetadata : List (Fin 27):=[0,3,19,24]
def levelItem : Routine 25:=sequence childHeader
  (sequence (ofProgram (unframeProgram 24 20 24 4))
    (sequence (clear 2) (sequence levelFieldsSum (sequence (clearRegisters levelMetadata) (pushBit 18 true)))))
def levelItemStore (store : Store 25) (node : Executable.Node) (target total value : Nat)
    (suffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update store 20 suffix)
    21 (total+levelContribution node target value).bits) 18 (true::store 18)
theorem levelItem_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (counter : (store 18).length=index.val)
    (target total value : Nat) (level : store 22=target.bits) (e25 : store 25=[])
    (accumulator : store 21=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 8000*((store 17).length+(store 20).length+total.size+target.size+1)^4,
      Executes levelItem store time (levelItemStore store nodes[index] target total value suffix):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=childHeader_executes store accepted tail status work e19
    nodes index nodeSuffix nodeInput counter
  let node:=nodes[index]
  let parsed:=childHeaderStore store node
  have parsing:=unframe_canonical_executes 24 20 24 4 (by decide) (by decide) (by decide)
    parsed value.bits suffix (by simp [parsed,childHeaderStore,input,Encoding.natural])
    (by simp [parsed,childHeaderStore,work])
  have outputEmpty : parsed 24=[]:=by simp [parsed,childHeaderStore,e24]
  rw [outputEmpty,List.append_nil] at parsing
  let ready:=Function.update (Function.update parsed 20 suffix) 24 value.bits
  have clearParent:=clear_executes (2:Fin 27) ready
  have parentValue : ready 2=(DagValidation.parentCode node).bits:=by simp [ready,parsed,childHeaderStore]
  rw [parentValue] at clearParent
  let prepared:=Function.update ready 2 []
  obtain ⟨sumTime,sumBound,sumRun⟩:=levelFieldsSum_executes prepared node target value total
    (by simp [prepared,ready,parsed,childHeaderStore]) (by simp [prepared])
    (by simp [prepared,ready,parsed,childHeaderStore,level]) (by simp [prepared,ready,parsed,childHeaderStore,e25])
    (by simp [prepared,ready]) (by simp [prepared,ready,parsed,childHeaderStore,accumulator])
    (by simp [prepared,ready,parsed,childHeaderStore,work]) (by simp [prepared,ready,parsed,childHeaderStore,work])
    (by simp [prepared,ready,parsed,childHeaderStore,work]) (by simp [prepared,ready,parsed,childHeaderStore,e26])
  let summed:=Function.update prepared 21 (total+levelContribution node target value).bits
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixSize:=DagValidation.nodeSuffix_length_le node
  have codePositive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have cleanupBound (r : Fin 27) (member : r∈levelMetadata) :
      (summed r).length ≤ (Encoding.node.encode node).length+value.size:=by
    simp only [levelMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change [node.leader].length ≤ _;simp only [List.length_cons,List.length_nil];omega
    · change (DagValidation.nodeSuffix node).length ≤ _;omega
    · change value.bits.length ≤ _;rw [Encoding.bits_length];omega
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes levelMetadata summed
    ((Encoding.node.encode node).length+value.size) cleanupBound
  let cleaned:=clearedStore levelMetadata summed
  have pushing:=pushBit_executes (18:Fin 27) true cleaned
  have indexValue : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,levelMetadata,summed,prepared,ready,parsed,childHeaderStore]
  rw [indexValue] at pushing
  have final : Function.update cleaned 18 (true::store 18)=levelItemStore store node target total value suffix:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,levelMetadata,summed,prepared,ready,parsed,
      childHeaderStore,levelItemStore,work,e19,e24]
  rw [final] at pushing
  have entryLength:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length ≤ (store 17).length:=by rw [nodeInput,List.length_append];omega
  have valueLength : value.size ≤ (store 20).length:=by rw [input,List.length_append,Encoding.natural_length];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+1
  have headerLimit : headerTime ≤ 7000*S^4:=by
    apply headerBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change clearTime ≤ 4*((Encoding.node.encode node).length+value.size+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (clearParent.sequence (sumRun.sequence (clearing.sequence pushing))))⟩
  simp only [Encoding.bits_length]
  change _ ≤ 8000*S^4
  dsimp only [S] at headerLimit linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def levelRangeSum (nodes : List Executable.Node) (target : Nat) : Nat → List Nat → Nat
  | _,[]=>0
  | start,value::values=>levelContribution (nodes[start]?.getD default) target value+
      levelRangeSum nodes target (start+1) values
theorem level_total_size (node : Executable.Node) (target total value : Nat) :
    (total+levelContribution node target value).size ≤ total.size+value.size+1:=by
  have sum:=nat_add_size_le total value
  by_cases selected : node.level=target
  · simpa only [levelContribution,if_pos selected] using sum
  · simp only [levelContribution,if_neg selected,Nat.add_zero]
    omega
theorem levelRangeSum_eq_map_range (nodes : List Executable.Node) (target start : Nat)
    (values : List Nat) : levelRangeSum nodes target start values=
      ((List.range values.length).map (fun offset=>
        levelContribution (nodes[start+offset]?.getD default) target (values[offset]?.getD 0))).sum:=by
  induction values generalizing start with
  | nil=>simp [levelRangeSum]
  | cons value values ih=>
    rw [levelRangeSum,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro offset _
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    rw [show start+1+offset=start+(offset+1) by omega]
theorem levelRangeSum_hidden (vista : Executable.Vista) (weights : Array Nat) (N r : Nat)
    (length : weights.size=vista.nodes.size) :
    N-levelRangeSum vista.nodes.toList (r+1) 0 weights.toList=
      RealizabilityVerifier.hidden N vista weights r:=by
  rw [levelRangeSum_eq_map_range,RealizabilityVerifier.hidden_scan]
  simp only [Array.length_toList,length,Nat.zero_add]
  apply congrArg (fun total=>N-total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [levelContribution,List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList,Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev AddWorkspace (extra : Nat) := Fin 20 ↪ Fin (extra+20)
variable {extra : Nat}
def AddWorkspace.currentEmitter (w : AddWorkspace extra) : BinaryPairEmitterWorkspace (extra+15) :=
  (⟨![6,7,3,15,16],by decide⟩ : Fin 5 ↪ Fin 20).trans w
def AddWorkspace.newEmitter (w : AddWorkspace extra) : BinaryPairEmitterWorkspace (extra+15) :=
  (⟨![8,9,3,15,16],by decide⟩ : Fin 5 ↪ Fin 20).trans w
def emitCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (emitBinaryPair (extra+15) w.currentEmitter) (pushBit (w 5) true)
theorem emitCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (buffer : store (w 15)=[]) (scratch : store (w 16)=[]) :
    Executes (emitCurrent extra w) store (9*((store (w 6)).length+(store (w 7)).length)+19)
      (Function.update (Function.update (Function.update (Function.update store
        (w 6) []) (w 7) []) (w 3)
        ((Encoding.frame (store (w 6))++Encoding.frame (store (w 7))).reverse++store (w 3)))
        (w 5) (true::store (w 5))) := by
  have emitting:=emitBinaryPair_executes (extra+15) w.currentEmitter store buffer scratch
  let emitted:=Function.update (Function.update (Function.update store (w 6) []) (w 7) []) (w 3)
    ((Encoding.frame (store (w 6))++Encoding.frame (store (w 7))).reverse++store (w 3))
  change Executes (emitBinaryPair (extra+15) w.currentEmitter) store
    (9*((store (w 6)).length+(store (w 7)).length)+17) emitted at emitting
  have pushing:=pushBit_executes (w 5) true emitted
  have counter : emitted (w 5)=store (w 5) := by simp [emitted,w.injective.eq_iff]
  rw [counter] at pushing
  simpa only [emitCurrent,show 9*((store (w 6)).length+(store (w 7)).length)+17+1+1=
    9*((store (w 6)).length+(store (w 7)).length)+19 by omega] using emitting.sequence pushing
def emitNew (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+17) (w 1) (w 8) (w 10)))
    (sequence (ofProgram (ListPrograms.copyProgram (extra+17) (w 2) (w 9) (w 10)))
      (sequence (emitBinaryPair (extra+15) w.newEmitter) (pushBit (w 5) true)))
theorem emitNew_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (empty : ∀ i∈([8,9,10,15,16]:List (Fin 20)),store (w i)=[]) :
    Executes (emitNew extra w) store (14*((store (w 1)).length+(store (w 2)).length)+25)
      (Function.update (Function.update store (w 3)
        ((Encoding.frame (store (w 1))++Encoding.frame (store (w 2))).reverse++store (w 3)))
        (w 5) (true::store (w 5))) := by
  have ne (i j : Fin 20) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  have first:=copy_executes (extra+17) (w 1) (w 8) (w 10)
    (ne 1 8 (by decide)) (ne 1 10 (by decide)) (ne 8 10 (by decide)) store (empty 10 (by simp))
  rw [empty 8 (by simp),List.append_nil] at first
  let one:=Function.update store (w 8) (store (w 1))
  have second:=copy_executes (extra+17) (w 2) (w 9) (w 10)
    (ne 2 9 (by decide)) (ne 2 10 (by decide)) (ne 9 10 (by decide)) one
    (by simp [one,w.injective.eq_iff,empty])
  have sourceAt : one (w 2)=store (w 2) := by simp [one,w.injective.eq_iff]
  have targetAt : one (w 9)=[] := by simp [one,w.injective.eq_iff,empty]
  rw [sourceAt,targetAt,List.append_nil] at second
  let copied:=Function.update one (w 9) (store (w 2))
  have emitting:=emitBinaryPair_executes (extra+15) w.newEmitter copied
    (by simp [AddWorkspace.newEmitter,copied,one,w.injective.eq_iff,empty])
    (by simp [AddWorkspace.newEmitter,copied,one,w.injective.eq_iff,empty])
  have current : copied (w.newEmitter 0)=store (w 1) := by simp [AddWorkspace.newEmitter,copied,one,w.injective.eq_iff]
  have increment : copied (w.newEmitter 1)=store (w 2) := by simp [AddWorkspace.newEmitter,copied]
  rw [current,increment] at emitting
  let emitted:=Function.update store (w 3)
    ((Encoding.frame (store (w 1))++Encoding.frame (store (w 2))).reverse++store (w 3))
  have final : Function.update (Function.update (Function.update copied
      (w.newEmitter 0) []) (w.newEmitter 1) []) (w.newEmitter 2)
      ((Encoding.frame (store (w 1))++Encoding.frame (store (w 2))).reverse++copied (w.newEmitter 2))=emitted := by
    funext r
    by_cases a : r=w 3
    · subst r;simp [AddWorkspace.newEmitter,copied,one,emitted,w.injective.eq_iff]
    · by_cases b : r=w 8
      · subst r;simp [AddWorkspace.newEmitter,emitted,w.injective.eq_iff,empty]
      · by_cases c : r=w 9
        · subst r;simp [AddWorkspace.newEmitter,emitted,w.injective.eq_iff,empty]
        · simp [AddWorkspace.newEmitter,copied,one,emitted,a,b,c]
  rw [final] at emitting
  have pushing:=pushBit_executes (w 5) true emitted
  have counter : emitted (w 5)=store (w 5) := by simp [emitted,w.injective.eq_iff]
  rw [counter] at pushing
  have composed:=first.sequence (second.sequence (emitting.sequence pushing))
  simpa only [emitNew,show 5*(store (w 1)).length+2+1+(5*(store (w 2)).length+2+1+
    (9*((store (w 1)).length+(store (w 2)).length)+17+1+1))=
      14*((store (w 1)).length+(store (w 2)).length)+25 by omega] using composed
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def appendEmitter : BinaryEmitterWorkspace 6 := ⟨![7,8,6,9],by decide⟩
def appendItemRoles : Fin 4 ↪ Fin 10 := ⟨![1,8,4,9],by decide⟩
def appendCanonical : Routine 8 :=
  sequence (ofProgram (ListPrograms.copyProgram 7 2 6 9))
    (sequence (pushBit 6 true)
      (sequence (ofProgram (Unary.toBinaryProgram 7 6 7 9))
        (sequence (ofProgram (ListPrograms.copyProgram 7 0 4 9))
          (sequence (ofProgram (unframeProgram 7 4 5 9))
            (sequence (clear 5) (sequence (emitBinary 6 appendEmitter)
              (sequence (ofProgram (ListPrograms.reverseProgram 8 4 8))
                (sequence (copyReverse 6 appendItemRoles)
                  (ofProgram (ListPrograms.reverseProgram 8 8 3))))))))))
def appendCanonicalBudget {α : Type} (codec : Encoding.Codec α) (values : List α) (value : α) : Nat :=
  4*(values.length+1)*(values.length+2)+5*values.length+
  5*((Encoding.list codec).encode values).length+6*values.length.bits.length+
  9*(values.length+1).bits.length+2*(Encoding.sequence codec values).length+
  7*(codec.encode value).length+2*((Encoding.list codec).encode (values++[value])).length+32
theorem sequence_append_one {α : Type} (codec : Encoding.Codec α) (values : List α) (value : α) :
    Encoding.sequence codec (values++[value])=Encoding.sequence codec values++codec.encode value := by
  induction values with
  | nil => simp [Encoding.sequence]
  | cons head tail ih => simp [Encoding.sequence,ih,List.append_assoc]
theorem appendCanonical_executes {α : Type} (codec : Encoding.Codec α)
    (values : List α) (value : α) (store : Store 8)
    (source : store 0=(Encoding.list codec).encode values) (item : store 1=codec.encode value)
    (count : store 2=List.replicate values.length true)
    (empty : ∀ r : Fin 10,3 ≤ r.val → store r=[]) :
    ∃ time ≤ appendCanonicalBudget codec values value,
      Executes appendCanonical store time
        (Function.update store 3 ((Encoding.list codec).encode (values++[value]))) := by
  have copyingCount := copy_executes 7 (2:Fin 10) 6 9 (by decide) (by decide) (by decide)
    store (empty 9 (by decide))
  rw [count,empty 6 (by decide),List.append_nil,List.length_replicate] at copyingCount
  let copiedCount := Function.update store 6 (List.replicate values.length true)
  have pushed := pushBit_executes (6:Fin 10) true copiedCount
  let increased := Function.update store 6 (List.replicate (values.length+1) true)
  have pushedResult : Function.update copiedCount 6 (true::copiedCount 6)=increased := by
    simp [copiedCount,increased,List.replicate_succ]
  rw [pushedResult] at pushed
  obtain ⟨binaryTime,binaryBound,binaryRun⟩ := toBinary_executes 7 (6:Fin 10) 7 9
    (by decide) (by decide) (by decide) increased 0
    (by simp [increased,empty]) (by simp [increased,empty])
  have counterAt : increased 6=List.replicate (values.length+1) true := by simp [increased]
  rw [counterAt,List.length_replicate,Nat.zero_add] at binaryRun binaryBound
  let binary := Function.update store 7 (values.length+1).bits
  have binaryResult : Function.update (Function.update increased 6 []) 7 (values.length+1).bits=binary := by
    simp [increased,binary,←empty 6 (by decide)]
  rw [binaryResult] at binaryRun
  have copyingInput := copy_executes 7 (0:Fin 10) 4 9 (by decide) (by decide) (by decide)
    binary (by simp [binary,empty])
  have original : binary 0=(Encoding.list codec).encode values := by simp [binary,source]
  have bufferEmpty : binary 4=[] := by simp [binary,empty]
  rw [original,bufferEmpty,List.append_nil] at copyingInput
  let copiedInput := Function.update binary 4 ((Encoding.list codec).encode values)
  have unframed := unframe_canonical_executes 7 (4:Fin 10) 5 9 (by decide) (by decide) (by decide)
    copiedInput values.length.bits (Encoding.sequence codec values)
    (by rfl) (by simp [copiedInput,binary,empty])
  have oldHeaderEmpty : copiedInput 5=[] := by simp [copiedInput,binary,empty]
  rw [oldHeaderEmpty,List.append_nil] at unframed
  let parsed := Function.update (Function.update copiedInput 4 (Encoding.sequence codec values)) 5 values.length.bits
  have clearing := clear_executes (5:Fin 10) parsed
  have headerAt : parsed 5=values.length.bits := by simp [parsed]
  rw [headerAt] at clearing
  let cleaned := Function.update parsed 5 []
  have emitted := emitBinary_executes 6 appendEmitter cleaned
    (by simp [appendEmitter,cleaned,parsed,copiedInput,binary,empty])
    (by simp [appendEmitter,cleaned,parsed,copiedInput,binary,empty])
  have newHeader : cleaned (appendEmitter 0)=(values.length+1).bits := by
    simp [appendEmitter,cleaned,parsed,copiedInput,binary]
  have reversedEmpty : cleaned (appendEmitter 1)=[] := by
    simp [appendEmitter,cleaned,parsed,copiedInput,binary,empty]
  rw [newHeader,reversedEmpty,List.append_nil] at emitted
  let header := Function.update (Function.update cleaned 7 []) 8 (Encoding.frame (values.length+1).bits).reverse
  have stream := reverse_executes 8 (4:Fin 10) 8 (by decide) header
  have streamAt : header 4=Encoding.sequence codec values := by
    simp [header,cleaned,parsed]
  rw [streamAt] at stream
  let streamed := Function.update (Function.update header 4 []) 8
    ((Encoding.sequence codec values).reverse++header 8)
  have appending := copyReverse_executes 6 appendItemRoles streamed
    (by simp [appendItemRoles,streamed])
    (by simp [appendItemRoles,streamed,header,cleaned,parsed,copiedInput,binary,empty])
  have itemAt : streamed (appendItemRoles 0)=codec.encode value := by
    simp [appendItemRoles,streamed,header,cleaned,parsed,copiedInput,binary,item]
  rw [itemAt] at appending
  let appended := Function.update streamed 8 ((codec.encode value).reverse++streamed 8)
  have appendedStream : Encoding.sequence codec (values++[value])=
      Encoding.sequence codec values++codec.encode value := sequence_append_one codec values value
  have complete : appended 8=((Encoding.list codec).encode (values++[value])).reverse := by
    simp [appended,streamed,header,Encoding.list,Encoding.natural,appendedStream,
      List.reverse_append,List.append_assoc]
  have finishing := reverse_executes 8 (8:Fin 10) 3 (by decide) appended
  have outputEmpty : appended 3=[] := by
    simp [appended,streamed,header,cleaned,parsed,copiedInput,binary,empty]
  rw [complete,outputEmpty,List.length_reverse,List.reverse_reverse,List.append_nil] at finishing
  have final : Function.update (Function.update appended 8 []) 3
      ((Encoding.list codec).encode (values++[value]))=
      Function.update store 3 ((Encoding.list codec).encode (values++[value])) := by
    funext r
    fin_cases r <;> simp [appended,streamed,header,cleaned,parsed,copiedInput,binary,empty]
  rw [final] at finishing
  refine ⟨_,?_,copyingCount.sequence (pushed.sequence (binaryRun.sequence
    (copyingInput.sequence (unframed.sequence (clearing.sequence (emitted.sequence
      (stream.sequence (appending.sequence finishing))))))))⟩
  dsimp only [appendCanonicalBudget]
  simp only [Nat.add_assoc,Nat.reduceAdd] at binaryBound
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
open Routine
theorem appendCanonicalBudget_polynomial {α : Type} (codec : Encoding.Codec α)
    (values : List α) (value : α) :
    appendCanonicalBudget codec values value ≤
      200*(values.length+((Encoding.list codec).encode values).length+(codec.encode value).length+1)^2 := by
  let N := values.length
  let L := ((Encoding.list codec).encode values).length
  let I := (codec.encode value).length
  let K := N+L+I+1
  have positive : 1 ≤ K := by omega
  have n : N ≤ K := by omega
  have l : L ≤ K := by omega
  have i : I ≤ K := by omega
  have n1 : N+1 ≤ K := by omega
  have n2 : N+2 ≤ 2*K := by omega
  have bits : N.bits.length ≤ K := by
    rw [Encoding.bits_length]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans n
  have nextBits : (N+1).bits.length ≤ K := by
    rw [Encoding.bits_length]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans n1
  have stream : (Encoding.sequence codec values).length ≤ L := by
    dsimp only [L]
    simp only [Encoding.list,List.length_append]
    omega
  have appended : Encoding.sequence codec (values++[value])=
      Encoding.sequence codec values++codec.encode value := sequence_append_one codec values value
  have output : ((Encoding.list codec).encode (values++[value])).length ≤ 4*K := by
    simp only [Encoding.list,List.length_append,List.length_cons,List.length_nil,Encoding.natural_length]
    rw [appended,List.length_append]
    rw [←Encoding.bits_length]
    change 2*(N+1).bits.length+1+((Encoding.sequence codec values).length+I) ≤ 4*K
    omega
  have multiplication := Nat.mul_le_mul n1 n2
  have square : K ≤ K^2 := Nat.le_self_pow (by decide) _
  change appendCanonicalBudget codec values value ≤ 200*K^2
  dsimp only [appendCanonicalBudget]
  change 4*(N+1)*(N+2)+5*N+5*L+6*N.bits.length+9*(N+1).bits.length+
    2*(Encoding.sequence codec values).length+7*I+
    2*((Encoding.list codec).encode (values++[value])).length+32 ≤ _
  nlinarith only [multiplication,n,l,i,bits,nextBits,stream,output,positive,square]
theorem appendCanonical_executes_polynomial {α : Type} (codec : Encoding.Codec α)
    (values : List α) (value : α) (store : Store 8)
    (source : store 0=(Encoding.list codec).encode values) (item : store 1=codec.encode value)
    (count : store 2=List.replicate values.length true)
    (empty : ∀ r : Fin 10,3 ≤ r.val → store r=[]) :
    ∃ time ≤ 200*((store 2).length+(store 0).length+(store 1).length+1)^2,
      Executes appendCanonical store time
        (Function.update store 3 ((Encoding.list codec).encode (values++[value]))) := by
  obtain ⟨time,bound,ran⟩ := appendCanonical_executes codec values value store source item count empty
  refine ⟨time,?_,ran⟩
  rw [source,item,count,List.length_replicate]
  exact bound.trans (appendCanonicalBudget_polynomial codec values value)
end Counting.StackMachine.EncodingPrograms
end


