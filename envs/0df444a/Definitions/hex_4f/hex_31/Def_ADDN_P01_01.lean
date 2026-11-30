-- Prove2me | Definitions.hex_4f.hex_31.Def_ADDN_P01_01
-- name    : ADDN_P01_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:55:34.496349+00:00
-- url     : https://prove2.me/theorems/4f31876f-4120-5acf-8b47-6cb8d2408d2f
-- title:
--   ADDN library part P01-1
-- statement:
--   Part 1 of segment `P01` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackEncodingDagParser`, `Counting.StackDagHeader`, `Counting.StackEncodingParserSkip`, `Counting.StackEncodingParserRead`, `Counting.StackEncodingDagRead`, `Counting.StackEncodingRelabel`, `Counting.StackEncodingParserRelabel`, `Counting.StackEncodingDagReadPreserving`, `Counting.StackDagSelectedHeader`, `Counting.StackDagSuccessor`, `Counting.DagSemantics`, `Counting.DagSemanticsImport`, `Counting.DagSemanticsWellFormed`, `Counting.DagSemanticsCanonical`, `Counting.DagSemanticsStructure`, `Counting.DagSemanticsCounts`, `Counting.DagSemanticsInjective`, `Counting.DagSemanticsClosure`, `Counting.DagSemanticsUpdate`, `Counting.DagSemanticsValidityNodes`, `Counting.StackEncodingIncomingSpec`, `Counting.StackDagParentFields`, `Counting.StackDagParentLookup`, `Counting.StackDagParentCheck`, `Counting.StackDagParentBounds`, `Counting.StackDagSourceLevel` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_MC_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_b9.hex_dc.Def_ADDN_MC_03

section
namespace Counting.StackMachine.EncodingPrograms.DagParser
set_option backward.isDefEq.respectTransparency false
def naturalRoles : ListWorkspace 9 where
  toFun i := ![0,3,5,1,6,9,2,10] i
  inj' := by decide
def innerRoles : FullListWorkspace 0 where
  toFun i := ![0,1,3,4,7,5,2,8,6,9,10,11,12,13,14,15,16] i
  inj' := by decide
def outerRoles : FullListWorkspace 0 where
  toFun i := ![0,1,3,4,8,5,2,7,6,9,10,11,12,13,14,15,16] i
  inj' := by decide
def natural : VerifiedParser 15 0 1 2 Nat Encoding.natural := naturalParser 9 naturalRoles
def boolean : VerifiedParser 15 0 1 2 Bool Encoding.boolean := booleanParser 15 0 1 2 (by decide) (by decide) (by decide)
def optionalNatural : VerifiedParser 15 0 1 2 (Option Nat) Encoding.optionalNatural :=
  natural.transport (fun value => value.map (·+1) |>.getD 0)
    (fun n => match n with | 0 => none | n+1 => some n)
    (by intro value;cases value <;> rfl)
    (by intro value;cases value <;> rfl)
def naturalPair : VerifiedParser 15 0 1 2 (Nat×Nat) (Encoding.product Encoding.natural Encoding.natural) :=
  natural.product (by decide) (by decide) (by decide) natural
def incoming : VerifiedParser 15 0 1 2 (List (Nat×Nat)) (Encoding.list (Encoding.product Encoding.natural Encoding.natural)) :=
  listParser 0 innerRoles naturalPair (by decide) (by
    intro value
    simp only [Encoding.product,List.length_append,Encoding.natural_length]
    omega)
def nodeFields : VerifiedParser 15 0 1 2 Encoding.NodeFields Encoding.nodeFields :=
  natural.product (by decide) (by decide) (by decide)
    (optionalNatural.product (by decide) (by decide) (by decide)
      (boolean.product (by decide) (by decide) (by decide)
        (natural.product (by decide) (by decide) (by decide) incoming)))
def node : VerifiedParser 15 0 1 2 Executable.Node Encoding.node :=
  nodeFields.transport (β := Executable.Node) (fun n => (n.level,n.parent,n.leader,n.degree,n.incoming))
    (fun fields => ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2⟩)
    (by intro value;rfl)
    (by intro value;rcases value with ⟨a,b,c,d,e⟩;rfl)
def nodes : VerifiedParser 15 0 1 2 (List Executable.Node) (Encoding.list Encoding.node) :=
  listParser 0 outerRoles node (by decide) (by
    intro value
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega)
def vistaFields : VerifiedParser 15 0 1 2 (List Executable.Node×Nat)
    (Encoding.product (Encoding.list Encoding.node) Encoding.natural) :=
  nodes.product (by decide) (by decide) (by decide) natural
def vista : VerifiedParser 15 0 1 2 Executable.Vista Encoding.vista :=
  vistaFields.transport (β := Executable.Vista) (fun v => (v.nodes.toList,v.bottom))
    (fun fields => ⟨fields.1.toArray,fields.2⟩)
    (by intro value;cases value;simp)
    (by intro value;cases value;simp)
def naturals : VerifiedParser 15 0 1 2 (List Nat) (Encoding.list Encoding.natural) :=
  listParser 0 innerRoles natural (by decide) (by intro value;rw [Encoding.natural_length];omega)
def verifierInput : VerifiedParser 15 0 1 2 (Executable.Vista × List Nat × Nat × Nat) Encoding.verifierInput :=
  vista.product (by decide) (by decide) (by decide)
    (naturals.product (by decide) (by decide) (by decide)
      (natural.product (by decide) (by decide) (by decide) natural))
theorem vista_accepts_iff (input : List Bool) :
    (vista.effect input).accepted=true ↔ ∃ value suffix, Encoding.vista.encode value++suffix=input :=
  vista.accepts_iff input
theorem vista_coefficient : vista.coefficient=3890 := rfl
theorem vista_exponent : vista.exponent=4 := rfl
end Counting.StackMachine.EncodingPrograms.DagParser
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
structure Header where
  level : List Bool
  parent : List Bool
  leader : List Bool
  suffix : List Bool
  accepted : Bool
  deriving DecidableEq,Repr
def header (input : List Bool) : Header :=
  let pair:=parsePair input
  let status:=booleanEffect pair.suffix
  ⟨pair.first,pair.second,status.code,status.suffix,pair.accepted && status.accepted⟩
abbrev HeaderWorkspace (extra : Nat):=Fin 6 ↪ Fin (extra+6)
def pairRoles (extra : Nat) (w : HeaderWorkspace extra) : Fin 5 ↪ Fin (extra+6) where
  toFun i:=w (![0,1,2,5,4] i)
  inj':=by
    intro a b equal
    have h:=w.injective equal
    fin_cases a <;> fin_cases b <;> simp_all
def headerRoutine (extra : Nat) (w : HeaderWorkspace extra) : Routine (extra+4) :=
  sequence (pairRoutine (extra+1) (pairRoles extra w))
    (booleanItem (extra+4) (w 0) (w 4) (w 3))
def headerStore (extra : Nat) (w : HeaderWorkspace extra)
    (store : Store (extra+4)) : Store (extra+4) :=
  let result:=header (store (w 0))
  fun r=>if r=w 0 then result.suffix else if r=w 1 then result.level++store r
    else if r=w 2 then result.parent++store r else if r=w 3 then result.leader.reverse++store r
    else if r=w 4 then result.accepted::store r else store r
theorem header_executes (extra : Nat) (w : HeaderWorkspace extra) (store : Store (extra+4))
    (scratch : store (w 5)=[]) :
    ∃ time ≤ 6*(store (w 0)).length+17,
      Executes (headerRoutine extra w) store time (headerStore extra w store) := by
  have ne (i j : Fin 6) (h : i≠j) : w i≠w j:=fun equal=>h (w.injective equal)
  obtain ⟨pairTime,pairBound,pairRun⟩:=pair_executes (extra+1) (pairRoles extra w)
    (pairRoles extra w).injective store scratch
  rw [pair_result_spec (extra+1) (pairRoles extra w) (pairRoles extra w).injective] at pairRun
  let paired:=pairExpected (extra+1) (pairRoles extra w) store
  have nextStatus : paired (w 4)=(parsePair (store (w 0))).accepted::store (w 4) := by
    simp [paired,pairExpected,pairRoles,w.injective.eq_iff]
  have nextSource : paired (w 0)=(parsePair (store (w 0))).suffix := by
    simp [paired,pairExpected,pairRoles]
  have booleanRun:=booleanItem_executes (extra+4) (w 0) (w 4) (w 3)
    (ne 0 4 (by decide)) (ne 0 3 (by decide)) (ne 4 3 (by decide)) paired
    (parsePair (store (w 0))).accepted (store (w 4)) nextStatus
  rw [nextSource] at booleanRun
  have composed:=pairRun.sequence booleanRun
  have result : parseStore (w 0) (w 4) (w 3) paired (parsePair (store (w 0))).accepted
      (store (w 4)) (booleanEffect (parsePair (store (w 0))).suffix)=headerStore extra w store := by
    funext r
    by_cases r0 : r=w 0
    · subst r;simp [parseStore,headerStore,header]
    · by_cases r1 : r=w 1
      · subst r;simp [parseStore,headerStore,header,paired,pairExpected,pairRoles,w.injective.eq_iff]
      · by_cases r2 : r=w 2
        · subst r;simp [parseStore,headerStore,header,paired,pairExpected,pairRoles,w.injective.eq_iff]
        · by_cases r3 : r=w 3
          · subst r;simp [parseStore,headerStore,header,paired,pairExpected,pairRoles,w.injective.eq_iff]
          · by_cases r4 : r=w 4
            · subst r;simp [parseStore,headerStore,header,w.injective.eq_iff]
            · by_cases r5 : r=w 5
              · subst r;simp [parseStore,headerStore,paired,pairExpected,pairRoles,w.injective.eq_iff,scratch]
              · simp [parseStore,headerStore,paired,pairExpected,pairRoles,r0,r1,r2,r3,r4,r5]
  rw [result] at composed
  refine ⟨_,?_,composed⟩
  change pairTime≤6*(store (w 0)).length+13 at pairBound
  split <;> omega
def parentCode (node : Executable.Node) : Nat:=node.parent.map (·+1) |>.getD 0
theorem header_node (node : Executable.Node) (suffix : List Bool) :
    header (Encoding.node.encode node++suffix)=
      ⟨node.level.bits,(parentCode node).bits,[node.leader],
        Encoding.natural.encode node.degree++
          (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix,true⟩ := by
  change header ((Encoding.natural.encode node.level++
    (Encoding.natural.encode (parentCode node)++
      ([node.leader]++(Encoding.natural.encode node.degree++
        (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming))))++suffix)=_
  simp only [List.append_assoc,header,parsePair,Encoding.natural,Encoding.unframe_frame,
    booleanEffect,Bool.true_and,List.cons_append,List.nil_append]
theorem header_suffix_le (input : List Bool) : (header input).suffix.length ≤ input.length := by
  have pair:=parsePair_length_bound input
  have tail : (booleanEffect (parsePair input).suffix).suffix.length≤(parsePair input).suffix.length := by
    cases suffix:(parsePair input).suffix <;> simp [booleanEffect]
  change (booleanEffect (parsePair input).suffix).suffix.length ≤ input.length
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def skipEffect (effect : List Bool → ParseEffect) (count : Nat) (input : List Bool) : ParseEffect :=
  {manyEffect effect count input with code:=[]}
theorem parseStore_clear_output {registers : Nat} {source status output : Fin (registers+2)}
    (so : source≠output) (statusOutput : status≠output) (store : Store registers)
    (accepted : Bool) (tail : List Bool) (effect : ParseEffect) (empty : store output=[]) :
    Function.update (parseStore source status output store accepted tail effect) output []=
      parseStore source status output store accepted tail {effect with code:=[]} := by
  funext r
  by_cases h : r=output
  · subst r; simp [parseStore,Ne.symm so,Ne.symm statusOutput,empty]
  · simp [parseStore,h]
namespace VerifiedParser
variable {registers : Nat} {source status output : Fin (registers+2)}
  {α : Type} {codec : Encoding.Codec α}
def skip (parser : VerifiedParser registers source status output α codec)
    (counter : Fin (registers+2)) : Routine registers :=
  sequence (forEach counter parser.routine) (clear output)
theorem skip_executes (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    (parser : VerifiedParser registers source status output α codec)
    (counter : Fin (registers+2)) (cs : counter≠source) (ct : counter≠status) (co : counter≠output)
    (unused : counter∉parser.work) (bits : List Bool) (store : Store registers)
    (accepted : Bool) (tail : List Bool) (statusEq : store status=accepted::tail)
    (workEmpty : ∀ r∈parser.work,store r=[]) (outputEmpty : store output=[])
    (counterEq : store counter=bits) (limit : Nat) (inputBound : (store source).length≤limit) :
    ∃ time ≤ bits.length*(2*Complexity.polynomial parser.coefficient parser.exponent limit+2)+3,
      Executes (parser.skip counter) store time
        (parseStore source status output (Function.update store counter []) accepted tail
          (skipEffect parser.effect bits.length (store source))) := by
  obtain ⟨time,bounded,executed⟩:=parser.loop_executes ss so statusOutput counter cs ct co unused
    bits store accepted tail statusEq workEmpty counterEq limit inputBound
  let result:=parseStore source status output (Function.update store counter []) accepted tail
    (manyEffect parser.effect bits.length (store source))
  have outputValue : result output=(manyEffect parser.effect bits.length (store source)).code.reverse := by
    simp [result,parseStore,Ne.symm so,Ne.symm statusOutput,Ne.symm co,outputEmpty]
  have clearing:=clear_executes output result
  rw [outputValue,List.length_reverse,parseStore_clear_output so statusOutput _ _ _ _
    (by simp [Ne.symm co,outputEmpty])] at clearing
  have composed:=executed.sequence clearing
  refine ⟨_,?_,composed⟩
  have code:=parser.many_code_le bits.length (store source)
  have poly : Complexity.polynomial parser.coefficient parser.exponent (store source).length≤
      Complexity.polynomial parser.coefficient parser.exponent limit := by
    unfold Complexity.polynomial
    gcongr
  have codeBound:=code.trans (Nat.mul_le_mul_left bits.length poly)
  nlinarith
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def readEffect (effect : List Bool → ParseEffect) (count : Nat) : List Bool → ParseEffect :=
  productEffect (skipEffect effect count) effect
namespace VerifiedParser
variable {registers : Nat} {source status output : Fin (registers+2)}
  {α : Type} {codec : Encoding.Codec α}
  (parser : VerifiedParser registers source status output α codec)
def read (counter : Fin (registers+2)) : Routine registers :=
  sequence (parser.skip counter) parser.routine
theorem read_suffix_le (count : Nat) (input : List Bool) :
    (readEffect parser.effect count input).suffix.length ≤ input.length :=
  (parser.suffix_le _).trans (parser.many_suffix_le count input)
theorem read_code_le (count : Nat) (input : List Bool) :
    (readEffect parser.effect count input).code.length ≤
      Complexity.polynomial parser.coefficient parser.exponent input.length := by
  have bound:=parser.code_le (manyEffect parser.effect count input).suffix
  have suffixBound:=parser.many_suffix_le count input
  have polynomial : Complexity.polynomial parser.coefficient parser.exponent
      (manyEffect parser.effect count input).suffix.length ≤
      Complexity.polynomial parser.coefficient parser.exponent input.length := by
    unfold Complexity.polynomial
    gcongr
  exact bound.trans polynomial
theorem read_sound (count : Nat) (input : List Bool)
    (accepted : (readEffect parser.effect count input).accepted=true) :
    ∃ before : List α, ∃ value : α, before.length=count ∧
      Encoding.sequence codec before++codec.encode value++
        (readEffect parser.effect count input).suffix=input ∧
      (readEffect parser.effect count input).code=codec.encode value := by
  have both : (manyEffect parser.effect count input).accepted=true ∧
      (parser.effect (manyEffect parser.effect count input).suffix).accepted=true := by
    simpa only [readEffect,productEffect,skipEffect,Bool.and_eq_true] using accepted
  obtain ⟨before,length,splitBefore,_⟩:=parser.many_sound count input both.1
  obtain ⟨value,splitValue,codeValue⟩:=parser.sound _ both.2
  refine ⟨before,value,length,?_,?_⟩
  · change (Encoding.sequence codec before++codec.encode value)++
      (parser.effect (manyEffect parser.effect count input).suffix).suffix=input
    rw [List.append_assoc,splitValue,splitBefore]
  · simpa only [readEffect,productEffect,skipEffect,List.nil_append] using codeValue
theorem read_roundtrip (before : List α) (value : α) (suffix : List Bool) :
    readEffect parser.effect before.length
      (Encoding.sequence codec before++codec.encode value++suffix)=
      ⟨suffix,codec.encode value,true⟩ := by
  rw [List.append_assoc]
  simp only [readEffect,productEffect,skipEffect,parser.many_roundtrip,parser.roundtrip,
    List.nil_append,Bool.true_and]
theorem read_accepts_iff (count : Nat) (input : List Bool) :
    (readEffect parser.effect count input).accepted=true ↔
      ∃ before : List α, ∃ value suffix, before.length=count ∧
        Encoding.sequence codec before++codec.encode value++suffix=input := by
  constructor
  · intro accepted
    obtain ⟨before,value,length,split,_⟩:=parser.read_sound count input accepted
    exact ⟨before,value,_,length,split⟩
  · rintro ⟨before,value,suffix,length,rfl⟩
    rw [←length,parser.read_roundtrip]
theorem read_get (values : List α) (index : Fin values.length) (suffix : List Bool) :
    readEffect parser.effect index.val (Encoding.sequence codec values++suffix)=
      ⟨Encoding.sequence codec (values.drop (index.val+1))++suffix,
        codec.encode values[index],true⟩ := by
  have split : values=values.take index.val++values[index]::values.drop (index.val+1) := by
    have h:=List.take_append_drop index.val values
    rw [List.drop_eq_getElem_cons index.isLt] at h
    exact h.symm
  have takeLength : (values.take index.val).length=index.val := by
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt index.isLt)]
  have sequence_append (a b : List α) : Encoding.sequence codec (a++b)=
      Encoding.sequence codec a++Encoding.sequence codec b := by
    induction a with
    | nil => rfl
    | cons head a ih => simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
  conv_lhs => arg 3; arg 1; rw [split]
  rw [sequence_append]
  simp only [Encoding.sequence,List.append_assoc]
  have result:=parser.read_roundtrip (values.take index.val) values[index]
    (Encoding.sequence codec (values.drop (index.val+1))++suffix)
  simpa only [takeLength,List.append_assoc] using result
theorem read_executes (ss : source≠status) (so : source≠output) (statusOutput : status≠output)
    (counter : Fin (registers+2)) (cs : counter≠source) (ct : counter≠status) (co : counter≠output)
    (unused : counter∉parser.work) (bits : List Bool) (store : Store registers)
    (accepted : Bool) (tail : List Bool) (statusEq : store status=accepted::tail)
    (workEmpty : ∀ r∈parser.work,store r=[]) (outputEmpty : store output=[])
    (counterEq : store counter=bits) (limit : Nat) (inputBound : (store source).length ≤ limit) :
    ∃ time ≤ bits.length*(2*Complexity.polynomial parser.coefficient parser.exponent limit+2)+
        Complexity.polynomial parser.coefficient parser.exponent limit+4,
      Executes (parser.read counter) store time
        (parseStore source status output (Function.update store counter []) accepted tail
          (readEffect parser.effect bits.length (store source))) := by
  obtain ⟨skipTime,skipBound,skipRun⟩:=parser.skip_executes ss so statusOutput counter cs ct co unused
    bits store accepted tail statusEq workEmpty outputEmpty counterEq limit inputBound
  let middle:=parseStore source status output (Function.update store counter []) accepted tail
    (skipEffect parser.effect bits.length (store source))
  have nextStatus : middle status=
      (accepted && (skipEffect parser.effect bits.length (store source)).accepted)::tail := by
    simp [middle,parseStore,Ne.symm ss]
  have nextSource : middle source=(manyEffect parser.effect bits.length (store source)).suffix := by
    simp [middle,parseStore,skipEffect]
  have nextEmpty (r : Fin (registers+2)) (member : r∈parser.work) : middle r=[] := by
    obtain ⟨r0,r1,r2⟩:=parser.separate r member
    have rc : r≠counter := by intro h; subst r; exact unused member
    simpa only [middle,parseStore,if_neg r0,if_neg r1,if_neg r2,Function.update_of_ne rc] using
      workEmpty r member
  obtain ⟨readTime,readBound,readRun⟩:=parser.executes middle
    (accepted && (skipEffect parser.effect bits.length (store source)).accepted) tail nextStatus nextEmpty
  rw [nextSource] at readRun readBound
  have composed:=skipRun.sequence readRun
  change Executes _ _ _ (parseStore source status output
    (parseStore source status output (Function.update store counter []) accepted tail
      (skipEffect parser.effect bits.length (store source)))
    (accepted && (skipEffect parser.effect bits.length (store source)).accepted) tail
    (parser.effect (manyEffect parser.effect bits.length (store source)).suffix)) at composed
  rw [parseStore_product source status output ss so statusOutput] at composed
  refine ⟨skipTime+1+readTime,?_,composed⟩
  have restBound:=(parser.many_suffix_le bits.length (store source)).trans inputBound
  have polynomial : Complexity.polynomial parser.coefficient parser.exponent
      (manyEffect parser.effect bits.length (store source)).suffix.length ≤
      Complexity.polynomial parser.coefficient parser.exponent limit := by
    unfold Complexity.polynomial
    gcongr
  omega
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms.DagParser
open Routine
set_option backward.isDefEq.respectTransparency false
def nodeRead : Routine 15 := node.read 8
def nodeReadEffect (index : Nat) (input : List Bool) : ParseEffect :=
  readEffect node.effect index input
theorem nodeRead_executes (store : Store 15) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail) (workEmpty : ∀ r∈node.work,store r=[])
    (outputEmpty : store 2=[]) :
    ∃ time ≤ (2*(store 8).length+1)*2029*((store 0).length+1)^3+2*(store 8).length+4,
      Executes nodeRead store time
        (parseStore 0 1 2 (Function.update store 8 []) accepted tail
          (nodeReadEffect (store 8).length (store 0))) := by
  obtain ⟨time,bounded,executed⟩:=node.read_executes (by decide) (by decide) (by decide)
    8 (by decide) (by decide) (by decide) (by decide) (store 8) store accepted tail
    statusEq workEmpty outputEmpty rfl (store 0).length (le_refl _)
  refine ⟨time,?_,executed⟩
  change time≤(store 8).length*(2*(2029*((store 0).length+1)^3)+2)+
    2029*((store 0).length+1)^3+4 at bounded
  nlinarith
theorem nodeRead_accepts_iff (index : Nat) (input : List Bool) :
    (nodeReadEffect index input).accepted=true ↔
      ∃ before : List Executable.Node, ∃ value suffix, before.length=index ∧
        Encoding.sequence Encoding.node before++Encoding.node.encode value++suffix=input :=
  node.read_accepts_iff index input
theorem nodeRead_roundtrip (before : List Executable.Node) (value : Executable.Node)
    (suffix : List Bool) :
    nodeReadEffect before.length
      (Encoding.sequence Encoding.node before++Encoding.node.encode value++suffix)=
      ⟨suffix,Encoding.node.encode value,true⟩ :=
  node.read_roundtrip before value suffix
theorem nodeRead_get (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) :
    nodeReadEffect index.val (Encoding.sequence Encoding.node values++suffix)=
      ⟨Encoding.sequence Encoding.node (values.drop (index.val+1))++suffix,
        Encoding.node.encode values[index],true⟩ :=
  node.read_get values index suffix
end Counting.StackMachine.EncodingPrograms.DagParser
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
abbrev mapRegisters {source target : Nat} (roles : Fin (source+2) ↪ Fin (target+2))
    (routine : Routine source) : Routine target := relocate routine roles
theorem mapRegisters_executes {source target : Nat} (roles : Fin (source+2) ↪ Fin (target+2))
    (routine : Routine source) (store : Store target) (time : Nat) (result : Store source)
    (executed : Executes routine (fun r=>store (roles r)) time result) :
    ∃ output : Store target, Executes (mapRegisters roles routine) store time output ∧
      (∀ r,output (roles r)=result r) ∧
      (∀ r,(∀ i,roles i≠r) → output r=store r) := by
  refine ⟨relocatedStore roles store result,relocate_executes routine roles store time result executed,?_,?_⟩
  · intro r; exact relocatedStore_at roles store result r
  · intro r outside; exact relocatedStore_outside roles store result r outside
end Counting.StackMachine.Routine
end
section
namespace Counting.StackMachine.EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem parseStore_project {small large : Nat} (roles : Fin (small+2) ↪ Fin (large+2))
    (source status output : Fin (small+2)) (store : Routine.Store large)
    (accepted : Bool) (tail : List Bool) (effect : ParseEffect) (r : Fin (small+2)) :
    parseStore (roles source) (roles status) (roles output) store accepted tail effect (roles r)=
      parseStore source status output (fun i=>store (roles i)) accepted tail effect r := by
  simp only [parseStore,roles.injective.eq_iff]
namespace VerifiedParser
def relabel {small large : Nat} {source status output : Fin (small+2)}
    {α : Type} {codec : Encoding.Codec α} (roles : Fin (small+2) ↪ Fin (large+2))
    (parser : VerifiedParser small source status output α codec) :
    VerifiedParser large (roles source) (roles status) (roles output) α codec where
  work:=parser.work.map roles
  separate r member:=by
    obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp member
    obtain ⟨first,second,third⟩:=parser.separate i inside
    exact ⟨fun h=>first (roles.injective h),fun h=>second (roles.injective h),
      fun h=>third (roles.injective h)⟩
  routine:=Routine.mapRegisters roles parser.routine
  effect:=parser.effect
  coefficient:=parser.coefficient
  exponent:=parser.exponent
  suffix_le:=parser.suffix_le
  code_le:=parser.code_le
  sound:=parser.sound
  roundtrip:=parser.roundtrip
  executes store accepted tail statusEq workEmpty:=by
    have work (r : Fin (small+2)) (member : r∈parser.work) : store (roles r)=[] :=
      workEmpty (roles r) (Finset.mem_map.mpr ⟨r,member,rfl⟩)
    obtain ⟨time,bounded,executed⟩:=parser.executes (fun r=>store (roles r)) accepted tail statusEq work
    obtain ⟨result,ran,inside,outside⟩:=Routine.mapRegisters_executes roles parser.routine store time
      (parseStore source status output (fun r=>store (roles r)) accepted tail
        (parser.effect (store (roles source)))) executed
    have resultEq : result=parseStore (roles source) (roles status) (roles output) store accepted tail
        (parser.effect (store (roles source))) := by
      funext r
      by_cases member : ∃ i,roles i=r
      · obtain ⟨i,rfl⟩:=member
        rw [parseStore_project]
        exact inside i
      · have external : ∀ i,roles i≠r := by simpa only [not_exists] using member
        rw [outside r external]
        simp only [parseStore,if_neg (Ne.symm (external source)),if_neg (Ne.symm (external status)),
          if_neg (Ne.symm (external output))]
    rw [resultEq] at ran
    exact ⟨time,bounded,ran⟩
end VerifiedParser
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms.DagParser
open Routine
set_option backward.isDefEq.respectTransparency false
def nodeRoles : Fin 17 ↪ Fin 20 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 20=>r.val) equal
def wideNode : VerifiedParser 18 0 1 2 Executable.Node Encoding.node := node.relabel nodeRoles
def preservingNodeRead : Routine 18 :=
  sequence (ofProgram (ListPrograms.copyProgram 17 17 0 3))
    (sequence (ofProgram (ListPrograms.copyProgram 17 18 8 3))
      (sequence (wideNode.read 8)
        (sequence (clear 0) (ofProgram (ListPrograms.reverseProgram 18 2 19)))))
def preservingNodeStore (store : Store 18) (accepted : Bool) (tail : List Bool)
    (effect : ParseEffect) : Store 18 :=
  Function.update (Function.update store 1 ((accepted && effect.accepted)::tail)) 19 effect.code
theorem preservingNodeRead_executes (store : Store 18) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail)
    (workspaceEmpty : ∀ r : Fin 17,r≠1 → store (nodeRoles r)=[])
    (outputEmpty : store 19=[]) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+14,
      Executes preservingNodeRead store time
        (preservingNodeStore store accepted tail (nodeReadEffect (store 18).length (store 17))) := by
  have empty0 : store 0=[]:=workspaceEmpty 0 (by decide)
  have empty2 : store 2=[]:=workspaceEmpty 2 (by decide)
  have empty3 : store 3=[]:=workspaceEmpty 3 (by decide)
  have empty8 : store 8=[]:=workspaceEmpty 8 (by decide)
  have copySource:=copy_executes 17 17 0 3 (by decide) (by decide) (by decide) store empty3
  rw [empty0,List.append_nil] at copySource
  let sourceCopied:=Function.update store 0 (store 17)
  have copyIndex:=copy_executes 17 18 8 3 (by decide) (by decide) (by decide) sourceCopied
    (by simp [sourceCopied,empty3])
  have indexSource : sourceCopied 18=store 18:=by simp [sourceCopied]
  have indexTarget : sourceCopied 8=[]:=by simp [sourceCopied,empty8]
  rw [indexSource,indexTarget,List.append_nil] at copyIndex
  let copied:=Function.update sourceCopied 8 (store 18)
  have copiedSource : copied 0=store 17:=by simp [copied,sourceCopied]
  have copiedIndex : copied 8=store 18:=by simp [copied]
  have copiedStatus : copied 1=accepted::tail:=by simp [copied,sourceCopied,statusEq]
  have copiedOutput : copied 2=[]:=by simp [copied,sourceCopied,empty2]
  have work (r : Fin 20) (member : r∈wideNode.work) : copied r=[] := by
    change r∈node.work.map nodeRoles at member
    obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp member
    obtain ⟨i0,i1,_⟩:=node.separate i inside
    have i8 : i≠8:=by intro h;subst i;exact (by decide : (8:Fin 17)∉node.work) inside
    have r0 : nodeRoles i≠0:=by intro h;apply i0;exact nodeRoles.injective h
    have r8 : nodeRoles i≠8:=by intro h;apply i8;exact nodeRoles.injective h
    simp only [copied,sourceCopied,Function.update_of_ne r0,Function.update_of_ne r8]
    exact workspaceEmpty i i1
  obtain ⟨readTime,readBound,readRun⟩:=wideNode.read_executes (by decide) (by decide) (by decide)
    8 (by decide) (by decide) (by decide) (by decide) (store 18) copied accepted tail copiedStatus
    work copiedOutput copiedIndex (store 17).length (by rw [copiedSource])
  rw [copiedSource] at readRun
  let effect:=nodeReadEffect (store 18).length (store 17)
  let parsed:=parseStore 0 1 2 (Function.update copied 8 []) accepted tail effect
  have parsedSource : parsed 0=effect.suffix:=by simp [parsed,parseStore]
  have parsedOutput : parsed 2=effect.code.reverse:=by
    simp [parsed,parseStore,copied,sourceCopied,empty2]
  have parsedTarget : parsed 19=[]:=by simp [parsed,parseStore,copied,sourceCopied,outputEmpty]
  have clearing:=clear_executes 0 parsed
  rw [parsedSource] at clearing
  have reversing:=reverse_executes 18 2 19 (by decide) (Function.update parsed 0 [])
  have reverseSource : Function.update parsed 0 [] 2=effect.code.reverse:=by simp [parsedOutput]
  have reverseTarget : Function.update parsed 0 [] 19=[]:=by simp [parsedTarget]
  rw [reverseSource,reverseTarget,List.length_reverse,List.reverse_reverse,List.append_nil] at reversing
  have composed:=copySource.sequence (copyIndex.sequence (readRun.sequence (clearing.sequence reversing)))
  have resultEq : Function.update (Function.update (Function.update parsed 0 []) 2 []) 19 effect.code=
      preservingNodeStore store accepted tail effect := by
    funext r
    by_cases r0 : r=0
    · subst r; simp [preservingNodeStore,empty0]
    · by_cases r1 : r=1
      · subst r; simp [parsed,parseStore,preservingNodeStore]
      · by_cases r2 : r=2
        · subst r; simp [preservingNodeStore,empty2]
        · by_cases r8 : r=8
          · subst r; simp [parsed,parseStore,preservingNodeStore,empty8]
          · by_cases r19 : r=19
            · subst r; simp [preservingNodeStore]
            · simp [parsed,parseStore,preservingNodeStore,copied,sourceCopied,r0,r1,r2,r8,r19]
  rw [resultEq] at composed
  refine ⟨_,?_,composed⟩
  have suffixBound:=node.read_suffix_le (store 18).length (store 17)
  have codeBound:=node.read_code_le (store 18).length (store 17)
  change effect.code.length≤2029*((store 17).length+1)^3 at codeBound
  change readTime≤(store 18).length*(2*(2029*((store 17).length+1)^3)+2)+
    2029*((store 17).length+1)^3+4 at readBound
  change effect.suffix.length≤(store 17).length at suffixBound
  nlinarith
theorem preservingNodeRead_get (store : Store 18) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail)
    (workspaceEmpty : ∀ r : Fin 17,r≠1 → store (nodeRoles r)=[])
    (outputEmpty : store 19=[]) (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) (sourceEq : store 17=Encoding.sequence Encoding.node values++suffix)
    (indexEq : (store 18).length=index.val) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+14,
      Executes preservingNodeRead store time (Function.update store 19 (Encoding.node.encode values[index])) := by
  obtain ⟨time,bounded,executed⟩:=preservingNodeRead_executes store accepted tail statusEq workspaceEmpty outputEmpty
  rw [sourceEq,indexEq,nodeRead_get] at executed
  have same : preservingNodeStore store accepted tail
      ⟨Encoding.sequence Encoding.node (values.drop (index.val+1))++suffix,
        Encoding.node.encode values[index],true⟩=
      Function.update store 19 (Encoding.node.encode values[index]) := by
    simp only [preservingNodeStore,Bool.and_true,←statusEq,Function.update_eq_self]
  rw [same] at executed
  exact ⟨time,bounded,executed⟩
end Counting.StackMachine.EncodingPrograms.DagParser
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def selectedHeaderRoles : HeaderWorkspace 14 := ⟨![19,0,2,3,1,4],by decide⟩
def selectedHeader : Routine 18 :=
  sequence DagParser.preservingNodeRead
    (sequence (headerRoutine 14 selectedHeaderRoles) (ofProgram (combineFlagsProgram 18 1)))
def nodeSuffix (node : Executable.Node) : List Bool:=
  Encoding.natural.encode node.degree++
    (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming
def selectedHeaderStore (store : Store 18) (node : Executable.Node) : Store 18 :=
  fun r=>if r=19 then nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (parentCode node).bits else if r=3 then [node.leader] else store r
theorem selectedHeader_get (store : Store 18) (accepted : Bool) (tail : List Bool)
    (statusEq : store 1=accepted::tail)
    (workspaceEmpty : ∀ r : Fin 17,r≠1 → store (DagParser.nodeRoles r)=[])
    (outputEmpty : store 19=[]) (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) (sourceEq : store 17=Encoding.sequence Encoding.node values++suffix)
    (indexEq : (store 18).length=index.val) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode values[index]).length+36,
      Executes selectedHeader store time (selectedHeaderStore store values[index]) := by
  obtain ⟨readTime,readBound,readRun⟩:=DagParser.preservingNodeRead_get store accepted tail
    statusEq workspaceEmpty outputEmpty values index suffix sourceEq indexEq
  let node:=values[index]
  let readStore:=Function.update store 19 (Encoding.node.encode node)
  have empty0 : store 0=[]:=workspaceEmpty 0 (by decide)
  have empty2 : store 2=[]:=workspaceEmpty 2 (by decide)
  have empty3 : store 3=[]:=workspaceEmpty 3 (by decide)
  have empty4 : store 4=[]:=workspaceEmpty 4 (by decide)
  obtain ⟨headerTime,headerBound,headerRun⟩:=header_executes 14 selectedHeaderRoles readStore
    (by simp [readStore,selectedHeaderRoles,empty4])
  have readSource : readStore (selectedHeaderRoles 0)=Encoding.node.encode node:=by
    simp [readStore,selectedHeaderRoles]
  rw [readSource] at headerBound
  have decoded : header (Encoding.node.encode node)=
      ⟨node.level.bits,(parentCode node).bits,[node.leader],nodeSuffix node,true⟩ := by
    simpa only [List.append_nil,nodeSuffix] using header_node node []
  let parsed:=headerStore 14 selectedHeaderRoles readStore
  have parsedEq : parsed=Function.update (selectedHeaderStore store node) 1 (true::accepted::tail) := by
    funext r
    fin_cases r <;> simp [parsed,headerStore,selectedHeaderRoles,readStore,selectedHeaderStore,
      decoded,empty0,empty2,empty3,statusEq]
  have combined:=combineFlags_executes 18 1 parsed accepted true tail (by rw [parsedEq];simp)
  have restored : Function.update parsed 1 ((accepted && true)::tail)=selectedHeaderStore store node := by
    rw [parsedEq,Function.update_idem]
    have same : selectedHeaderStore store node 1=accepted::tail:=by simp [selectedHeaderStore,statusEq]
    simp only [Bool.and_true,←same,Function.update_eq_self]
  rw [restored] at combined
  dsimp only [node] at headerBound
  refine ⟨readTime+1+(headerTime+1+3),by omega,readRun.sequence (headerRun.sequence combined)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def successorRoles (extra : Nat) (w : Fin 7 ↪ Fin (extra+7)) : Fin 6 ↪ Fin (extra+7) where
  toFun i:=w (![3,1,2,4,5,6] i)
  inj':=by
    intro a b equal
    have h:=w.injective equal
    fin_cases a <;> fin_cases b <;> simp_all
def successorGuard (extra : Nat) (w : Fin 7 ↪ Fin (extra+7)) : Routine (extra+5) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+4) (w 0) (w 3) (w 4)))
    (sequence (incrementRoutine (extra+4) (w 6) (w 3) (w 4))
      (sequence (equalityGuard (extra+1) (successorRoles extra w)) (clear (w 3))))
def successorCost (before after : List Bool) : Nat:=
  (5*before.length+2)+1+((4*Machine.carryLength before+7)+1+
    ((Compare.preservingCost (Machine.increment before) after+4)+1+
      ((Machine.increment before).length+1)))
theorem successorGuard_executes (extra : Nat) (w : Fin 7 ↪ Fin (extra+7))
    (store : Store (extra+5)) (accepted : Bool) (tail : List Bool)
    (flag : store (w 2)=accepted::tail)
    (work : ∀ i : Fin 7,i∈({3,4,5,6}:Finset (Fin 7)) → store (w i)=[]) :
    Executes (successorGuard extra w) store (successorCost (store (w 0)) (store (w 1)))
      (Function.update store (w 2)
        ((accepted && decide (Machine.increment (store (w 0))=store (w 1)))::tail)) := by
  have ne (i j : Fin 7) (h : i≠j) : w i≠w j:=fun equal=>h (w.injective equal)
  have copied:=copy_executes (extra+4) (w 0) (w 3) (w 4) (ne 0 3 (by decide))
    (ne 0 4 (by decide)) (ne 3 4 (by decide)) store (work 4 (by decide))
  rw [work 3 (by decide),List.append_nil] at copied
  let middle:=Function.update store (w 3) (store (w 0))
  have incremented:=increment_executes (extra+4) (w 6) (w 3) (w 4) (ne 6 3 (by decide))
    (ne 6 4 (by decide)) (ne 3 4 (by decide)) middle
    (by simp [middle,w.injective.eq_iff,work 6 (by decide)])
    (by simp [middle,w.injective.eq_iff,work 4 (by decide)])
  simp only [middle,Function.update_self,Function.update_idem] at incremented
  let increased:=Function.update store (w 3) (Machine.increment (store (w 0)))
  have compared:=equalityGuard_executes (extra+1) (successorRoles extra w) increased accepted tail
    (by simp [successorRoles,increased,w.injective.eq_iff,flag])
    (by simp [successorRoles,increased,w.injective.eq_iff,work 4 (by decide)])
    (by simp [successorRoles,increased,w.injective.eq_iff,work 5 (by decide)])
    (by simp [successorRoles,increased,w.injective.eq_iff,work 6 (by decide)])
  change Executes (equalityGuard (extra+1) (successorRoles extra w)) increased
    (Compare.preservingCost (increased (w 3)) (increased (w 1))+4)
    (Function.update increased (w 2)
      ((accepted && decide (increased (w 3)=increased (w 1)))::tail)) at compared
  have value3 : increased (w 3)=Machine.increment (store (w 0)):=by simp [increased]
  have value1 : increased (w 1)=store (w 1):=by simp [increased,w.injective.eq_iff]
  rw [value3,value1] at compared
  let checked:=Function.update increased (w 2)
    ((accepted && decide (Machine.increment (store (w 0))=store (w 1)))::tail)
  have clearing:=clear_executes (w 3) checked
  have clearValue : checked (w 3)=Machine.increment (store (w 0)):=by
    simp [checked,increased,w.injective.eq_iff]
  rw [clearValue] at clearing
  have restored : Function.update checked (w 3) []=
      Function.update store (w 2)
        ((accepted && decide (Machine.increment (store (w 0))=store (w 1)))::tail) := by
    funext r
    by_cases first : r=w 3
    · subst r;simp [w.injective.eq_iff,work 3 (by decide)]
    · simp [checked,increased,Function.update_apply,first]
  rw [restored] at clearing
  exact copied.sequence (incremented.sequence (compared.sequence clearing))
theorem increment_length_le (bits : List Bool) :
    (Machine.increment bits).length ≤ bits.length+1 := by
  induction bits with
  | nil => simp [Machine.increment]
  | cons bit bits ih =>
    cases bit with
    | false => simp [Machine.increment]
    | true => simpa only [Machine.increment,List.length_cons] using Nat.succ_le_succ ih
theorem successorCost_le (before after : List Bool) :
    successorCost before after≤16*before.length+6*after.length+35 := by
  have carry:=Machine.carryLength_le before
  have increment:=increment_length_le before
  have compare:=Compare.preservingCost_le (Machine.increment before) after
  unfold successorCost
  omega
theorem successor_naturals (a b : Nat) :
    decide (Machine.increment a.bits=b.bits)=decide (a+1=b) := by
  rw [Machine.increment_bits]
  simp only [Encoding.bits_injective.eq_iff]
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
def bundleMessages {α : Type} (value : Nat → α) (bundles : List (Nat × Nat)) : Multiset α :=
  (bundles.map (fun edge => Multiset.replicate edge.2 (value edge.1))).sum
@[simp] theorem bundleMessages_nil {α : Type} (value : Nat → α) :
    bundleMessages value [] = 0 := rfl
@[simp] theorem bundleMessages_cons {α : Type} (value : Nat → α)
    (edge : Nat × Nat) (rest : List (Nat × Nat)) :
    bundleMessages value (edge :: rest) =
      Multiset.replicate edge.2 (value edge.1) + bundleMessages value rest := rfl
theorem bundleMessages_addCount {α : Type} (value : Nat → α)
    (index count : Nat) (bundles : List (Nat × Nat)) :
    bundleMessages value (addCount index count bundles) =
      Multiset.replicate count (value index) + bundleMessages value bundles := by
  induction bundles with
  | nil =>
      by_cases hc : count = 0 <;> simp [addCount, hc]
  | cons edge rest ih =>
      rcases edge with ⟨i, c⟩
      by_cases hc : count = 0
      · simp [addCount, hc]
      by_cases hi : index = i
      · subst i
        simp [addCount, hc, Multiset.replicate_add, add_assoc, add_comm]
      by_cases hlt : index < i
      · simp [addCount, hc, hi, hlt]
      · simp [addCount, hc, hi, hlt, ih, add_left_comm]
theorem bundleMessages_congr {α : Type} (left right : Nat → α)
    (bundles : List (Nat × Nat))
    (equal : ∀ edge ∈ bundles, left edge.1 = right edge.1) :
    bundleMessages left bundles = bundleMessages right bundles := by
  unfold bundleMessages
  congr 1
  apply List.map_congr_left
  intro edge he
  rw [equal edge he]
theorem bundleMessages_reindex {α : Type} (value : Nat → α)
    (mapping : Array Nat) (bundles accumulated : List (Nat × Nat)) :
    bundleMessages value
      (bundles.foldl (fun acc edge => addCount (mapping[edge.1]?.getD 0) edge.2 acc) accumulated) =
      bundleMessages (fun i => value (mapping[i]?.getD 0)) bundles +
        bundleMessages value accumulated := by
  induction bundles generalizing accumulated with
  | nil => simp
  | cons edge rest ih =>
      simp only [List.foldl_cons, ih, bundleMessages_addCount, bundleMessages_cons]
      ac_rfl
theorem bundleMessages_referenceMap {α : Type} (value : Nat → α)
    (mapping : Array Nat) (node : Node) :
    bundleMessages value (referenceMap mapping node).incoming =
      bundleMessages (fun i => value (mapping[i]?.getD 0)) node.incoming := by
  simpa only [referenceMap, bundleMessages_nil, add_zero] using
    bundleMessages_reindex value mapping node.incoming []
def decodeNode (vista : Vista) : (depth : Nat) → Nat → Counting.FullHistory depth
  | 0, index => (vista.node index).leader
  | depth + 1, index =>
      (decodeNode vista depth ((vista.node index).parent.getD 0),
        (vista.node index).degree,
        bundleMessages (decodeNode vista depth) (vista.node index).incoming)
def Vista.denotes (vista : Vista) : Counting.FullHistory (vista.node vista.bottom).level :=
  decodeNode vista (vista.node vista.bottom).level vista.bottom
@[simp] theorem initialVista_denotes (leader : Bool) :
    (initialVista leader).denotes = leader := rfl
def WellFormed (vista : Vista) : Prop :=
  ∀ index, index < vista.nodes.size →
    (vista.node index).level = 0 ∨
      ∃ parent, (vista.node index).parent = some parent ∧ parent < index ∧
        (vista.node parent).level + 1 = (vista.node index).level ∧
        ∀ edge ∈ (vista.node index).incoming,
          edge.1 < index ∧ (vista.node edge.1).level + 1 = (vista.node index).level
theorem wellFormed_of_valid (vista : Vista) (valid : vista.valid = true) :
    WellFormed vista := by
  intro index hi
  have hn : nodeValid vista index = true := by
    simp only [Vista.valid, Bool.and_eq_true] at valid
    exact List.all_eq_true.mp valid.1.1.2 index (List.mem_range.mpr hi)
  unfold nodeValid at hn
  dsimp only at hn
  by_cases hz : (vista.node index).level = 0
  · exact Or.inl hz
  · right
    simp only [beq_iff_eq, hz, if_false] at hn
    cases hp : (vista.node index).parent with
    | none => simp [hp] at hn
    | some parent =>
        simp only [hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
        exact ⟨parent, rfl, hn.1.1.1.1, hn.1.1.1.2,
          fun edge he => by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            using List.all_eq_true.mp hn.2 edge he⟩
def Extends (old new : Vista) : Prop :=
  ∀ index, index < old.nodes.size → new.node index = old.node index
theorem decodeNode_eq_of_extends (old new : Vista) (wellFormed : WellFormed old)
    (extension : Extends old new) (index : Nat) (inside : index < old.nodes.size) :
    decodeNode new (old.node index).level index = decodeNode old (old.node index).level index := by
  generalize hd : (old.node index).level = depth
  induction depth using Nat.strong_induction_on generalizing index with
  | h depth ih =>
      cases depth with
      | zero => simp only [decodeNode, extension index inside]
      | succ depth =>
          obtain hz | ⟨parent, hp, hpi, hpl, incoming⟩ := wellFormed index inside
          · omega
          have hpdepth : (old.node parent).level = depth := by omega
          have parentEqual := ih depth (by omega) parent (by omega) hpdepth
          simp only [decodeNode, extension index inside, hp, Option.getD_some]
          have messagesEqual := bundleMessages_congr (decodeNode new depth)
            (decodeNode old depth) (old.node index).incoming (by
              intro edge he
              obtain ⟨hei, hel⟩ := incoming edge he
              exact ih depth (by omega) edge.1 (by omega) (by omega))
          exact Prod.ext parentEqual (Prod.ext rfl messagesEqual)
def Relabels (source target : Vista) (mapping : Array Nat) : Prop :=
  ∀ index, index < source.nodes.size →
    target.node (mapping[index]?.getD 0) = referenceMap mapping (source.node index)
theorem decodeNode_eq_of_relabels (source target : Vista) (mapping : Array Nat)
    (wellFormed : WellFormed source) (relabels : Relabels source target mapping)
    (index : Nat) (inside : index < source.nodes.size) :
    decodeNode target (source.node index).level (mapping[index]?.getD 0) =
      decodeNode source (source.node index).level index := by
  generalize hd : (source.node index).level = depth
  induction depth using Nat.strong_induction_on generalizing index with
  | h depth ih =>
      cases depth with
      | zero => simp only [decodeNode, relabels index inside, referenceMap]
      | succ depth =>
          obtain hz | ⟨parent, hp, hpi, hpl, incoming⟩ := wellFormed index inside
          · omega
          have hpdepth : (source.node parent).level = depth := by omega
          have parentEqual := ih depth (by omega) parent (by omega) hpdepth
          simp only [decodeNode, relabels index inside]
          rw [bundleMessages_referenceMap]
          simp only [referenceMap, hp, Option.map_some, Option.getD_some]
          have messagesEqual := bundleMessages_congr
            (fun i => decodeNode target depth (mapping[i]?.getD 0))
            (decodeNode source depth) (source.node index).incoming (by
              intro edge he
              obtain ⟨hei, hel⟩ := incoming edge he
              exact ih depth (by omega) edge.1 (by omega) (by omega))
          exact Prod.ext parentEqual (Prod.ext rfl messagesEqual)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
instance : LawfulBEq Node where
  eq_of_beq := by
    intro a b h
    cases a
    cases b
    change instBEqNode.beq _ _ = true at h
    simpa only [instBEqNode.beq, Bool.and_eq_true, beq_iff_eq, Node.mk.injEq] using h
  rfl := by
    intro a
    cases a
    change instBEqNode.beq _ _ = true
    simp only [instBEqNode.beq, beq_self_eq_true, Bool.and_self]
def ReferencesBefore (node : Node) (bound : Nat) : Prop :=
  (∀ parent, node.parent = some parent → parent < bound) ∧
    ∀ edge ∈ node.incoming, edge.1 < bound
def Topological (vista : Vista) : Prop :=
  ∀ index, index < vista.nodes.size → ReferencesBefore (vista.node index) index
theorem topological_of_valid (vista : Vista) (valid : vista.valid = true) :
    Topological vista := by
  intro index hi
  have hn : nodeValid vista index = true := by
    simp only [Vista.valid, Bool.and_eq_true] at valid
    exact List.all_eq_true.mp valid.1.1.2 index (List.mem_range.mpr hi)
  unfold nodeValid at hn
  dsimp only at hn
  by_cases hz : (vista.node index).level = 0
  · simp only [beq_iff_eq, hz, if_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at hn
    constructor
    · intro parent hp
      rw [hn.1.1] at hp
      contradiction
    · intro edge he
      rw [hn.2] at he
      contradiction
  · simp only [beq_iff_eq, hz, if_false] at hn
    cases hp : (vista.node index).parent with
    | none => simp [hp] at hn
    | some parent =>
        simp only [hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
        constructor
        · intro p hpp
          have heq : parent = p := Option.some.inj (hp.symm.trans hpp)
          simpa only [heq] using hn.1.1.1.1
        · intro edge he
          have he' := List.all_eq_true.mp hn.2 edge he
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he'
          exact he'.1
theorem referenceMap_congr (left right : Array Nat) (node : Node)
    (parentEqual : ∀ p, node.parent = some p → left[p]?.getD 0 = right[p]?.getD 0)
    (incomingEqual : ∀ edge ∈ node.incoming,
      left[edge.1]?.getD 0 = right[edge.1]?.getD 0) :
    referenceMap left node = referenceMap right node := by
  have hp : node.parent.map (fun i => left[i]?.getD 0) =
      node.parent.map (fun i => right[i]?.getD 0) := by
    cases h : node.parent with
    | none => rfl
    | some p => simp only [Option.map_some, parentEqual p h]
  have foldEqual : ∀ (bundles : List (Nat × Nat)) (acc : List (Nat × Nat)),
      (∀ edge ∈ bundles, left[edge.1]?.getD 0 = right[edge.1]?.getD 0) →
      bundles.foldl (fun acc edge => addCount (left[edge.1]?.getD 0) edge.2 acc) acc =
        bundles.foldl (fun acc edge => addCount (right[edge.1]?.getD 0) edge.2 acc) acc := by
    intro bundles
    induction bundles with
    | nil => intros; rfl
    | cons edge rest ih =>
        intro acc equal
        simp only [List.foldl_cons, equal edge (List.mem_cons_self)]
        exact ih _ (fun edge he => equal edge (List.mem_cons_of_mem _ he))
  unfold referenceMap
  rw [hp, foldEqual node.incoming [] incomingEqual]
theorem referenceMap_push (mapping : Array Nat) (newIndex : Nat) (node : Node)
    (references : ReferencesBefore node mapping.size) :
    referenceMap (mapping.push newIndex) node = referenceMap mapping node := by
  apply referenceMap_congr
  · intro parent hp
    simp only [Array.getElem?_push_lt (references.1 parent hp),
      Array.getElem?_eq_getElem (references.1 parent hp)]
  · intro edge he
    simp only [Array.getElem?_push_lt (references.2 edge he),
      Array.getElem?_eq_getElem (references.2 edge he)]
theorem intern_size_le (nodes : Array Node) (node : Node) :
    nodes.size ≤ (intern nodes node).1.size := by
  unfold intern
  split <;> simp
theorem intern_index_lt (nodes : Array Node) (node : Node) :
    (intern nodes node).2 < (intern nodes node).1.size := by
  unfold intern
  split
  · rename_i index found
    exact List.mem_range.mp (List.mem_of_find?_eq_some found)
  · simp
theorem intern_node (nodes : Array Node) (node : Node) :
    (Vista.mk (intern nodes node).1 0).node (intern nodes node).2 = node := by
  unfold intern
  split
  · rename_i index found
    simpa only [Vista.node, beq_iff_eq] using List.find?_some found
  · simp [Vista.node]
theorem intern_extends (nodes : Array Node) (node : Node) :
    Extends ⟨nodes, 0⟩ ⟨(intern nodes node).1, 0⟩ := by
  intro index hi
  unfold intern
  split
  · rfl
  · simp only [Vista.node, Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
theorem importVista_mapping_size (pool : Array Node) (source : Vista) :
    (importVista pool source).2.size = source.nodes.size := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn with
  | nil => rfl
  | append_singleton nodes node ih =>
      simp only [importVista, ← Array.foldl_toList] at *
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil,
        Array.size_push, List.length_append, List.length_singleton, List.size_toArray] using
          congrArg (· + 1) ih
@[simp] theorem node_push_old (nodes : Array Node) (node : Node) (bottom index : Nat)
    (inside : index < nodes.size) :
    (Vista.mk (nodes.push node) bottom).node index = (Vista.mk nodes bottom).node index := by
  simp only [Vista.node, Array.getElem?_push_lt inside, Array.getElem?_eq_getElem inside]
@[simp] theorem node_push_last (nodes : Array Node) (node : Node) (bottom : Nat) :
    (Vista.mk (nodes.push node) bottom).node nodes.size = node := by simp [Vista.node]
theorem importVista_push (pool nodes : Array Node) (node : Node) (bottom : Nat) :
    importVista pool ⟨nodes.push node, bottom⟩ =
      let before := importVista pool ⟨nodes, bottom⟩
      let next := intern before.1 (referenceMap before.2 node)
      (next.1, before.2.push next.2) := by
  simp only [importVista, Array.foldl_push]
theorem importVista_correct (pool : Array Node) (source : Vista)
    (topological : Topological source) :
    pool.size ≤ (importVista pool source).1.size ∧
    Extends ⟨pool, 0⟩ ⟨(importVista pool source).1, 0⟩ ∧
    (∀ index, index < source.nodes.size →
      ((importVista pool source).2[index]?.getD 0) < (importVista pool source).1.size) ∧
    Relabels source ⟨(importVista pool source).1, 0⟩ (importVista pool source).2 := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn with
  | nil =>
      simp only [importVista, Array.foldl_empty]
      exact ⟨le_rfl, fun _ _ => rfl, by simp, by intro i hi; simp at hi⟩
  | append_singleton nodes node ih =>
      let previous : Vista := ⟨⟨nodes⟩, bottom⟩
      have pushed : (⟨nodes ++ [node]⟩ : Array Node) = previous.nodes.push node := by
        apply Array.ext'
        simp [previous]
      rw [pushed] at topological ⊢
      have oldTopo : Topological previous := by
        intro i hi
        have h := topological i (by simpa only [Array.size_push] using Nat.lt_succ_of_lt hi)
        simpa only [node_push_old _ _ _ _ hi] using h
      have ih := ih oldTopo
      let before := importVista pool previous
      let next := intern before.1 (referenceMap before.2 node)
      have mapSize : before.2.size = previous.nodes.size := importVista_mapping_size pool previous
      have newRefs : ReferencesBefore node before.2.size := by
        rw [mapSize]
        simpa only [node_push_last] using topological previous.nodes.size (by simp)
      rw [importVista_push]
      change pool.size ≤ next.1.size ∧ Extends ⟨pool, 0⟩ ⟨next.1, 0⟩ ∧
        (∀ index, index < (previous.nodes.push node).size →
          ((before.2.push next.2)[index]?.getD 0) < next.1.size) ∧
        Relabels ⟨previous.nodes.push node, bottom⟩ ⟨next.1, 0⟩ (before.2.push next.2)
      refine ⟨ih.1.trans (intern_size_le _ _), ?_, ?_, ?_⟩
      · intro i hi
        exact (intern_extends _ _ i (hi.trans_le ih.1)).trans (ih.2.1 i hi)
      · intro i hi
        have hib : i ≤ previous.nodes.size := Nat.le_of_lt_succ (by simpa using hi)
        rcases lt_or_eq_of_le hib with hlt | rfl
        · have him : i < before.2.size := by omega
          have oldInside : before.2[i]?.getD 0 < before.1.size := ih.2.2.1 i hlt
          simpa only [Array.getElem?_push_lt him, Array.getElem?_eq_getElem him] using
            oldInside.trans_le (intern_size_le before.1 (referenceMap before.2 node))
        · rw [← mapSize, Array.getElem?_push_size, Option.getD_some]
          exact intern_index_lt _ _
      · intro i hi
        have hib : i ≤ previous.nodes.size := Nat.le_of_lt_succ (by simpa using hi)
        rcases lt_or_eq_of_le hib with hlt | rfl
        · have him : i < before.2.size := by omega
          have oldRefs : ReferencesBefore (previous.node i) before.2.size := by
            obtain ⟨hp, he⟩ := oldTopo i hlt
            exact ⟨fun p h => (hp p h).trans him, fun edge h => (he edge h).trans him⟩
          rw [Array.getElem?_push_lt him, Option.getD_some, node_push_old _ _ _ _ hlt]
          rw [referenceMap_push _ _ _ oldRefs]
          have old := ih.2.2.2 i hlt
          have ext := intern_extends before.1 (referenceMap before.2 node)
            (before.2[i]?.getD 0) (ih.2.2.1 i hlt)
          simpa only [Array.getElem?_eq_getElem him, Option.getD_some] using ext.trans old
        · rw [node_push_last, referenceMap_push _ _ _ newRefs, ← mapSize,
            Array.getElem?_push_size, Option.getD_some]
          exact intern_node _ _
theorem importVista_decode (pool : Array Node) (source : Vista)
    (valid : source.valid = true) (index : Nat) (inside : index < source.nodes.size) :
    decodeNode ⟨(importVista pool source).1, 0⟩ (source.node index).level
      ((importVista pool source).2[index]?.getD 0) = decodeNode source (source.node index).level index :=
  decodeNode_eq_of_relabels source _ _ (wellFormed_of_valid source valid)
    (importVista_correct pool source (topological_of_valid source valid)).2.2.2 index inside
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem bundleKeys_addCount (property : Nat → Prop) (index count : Nat)
    (bundles : List (Nat × Nat)) (newKey : property index)
    (oldKeys : ∀ edge ∈ bundles, property edge.1) :
    ∀ edge ∈ addCount index count bundles, property edge.1 := by
  induction bundles with
  | nil =>
      by_cases h : count = 0 <;> simp [addCount, h, newKey]
  | cons pair rest ih =>
      rcases pair with ⟨i, c⟩
      have head : property i := oldKeys (i, c) (by simp)
      have tail : ∀ edge ∈ rest, property edge.1 := fun edge h => oldKeys edge (by simp [h])
      have recur := ih tail
      by_cases hc : count = 0
      · simpa only [addCount, beq_iff_eq, hc, if_true] using oldKeys
      by_cases hi : index = i
      · subst i
        simp only [addCount, beq_iff_eq, hc, if_false, if_true, List.mem_cons, forall_eq_or_imp]
        exact ⟨head, tail⟩
      by_cases hlt : index < i
      · simp only [addCount, beq_iff_eq, hc, hi, hlt, if_false, if_true,
          List.mem_cons, forall_eq_or_imp]
        exact ⟨newKey, head, tail⟩
      · simp only [addCount, beq_iff_eq, hc, hi, hlt, if_false,
          List.mem_cons, forall_eq_or_imp]
        exact ⟨head, recur⟩
theorem bundleKeys_reindex (property : Nat → Prop) (mapping : Array Nat)
    (bundles accumulated : List (Nat × Nat))
    (mapped : ∀ edge ∈ bundles, property (mapping[edge.1]?.getD 0))
    (old : ∀ edge ∈ accumulated, property edge.1) :
    ∀ edge ∈ bundles.foldl
      (fun acc edge => addCount (mapping[edge.1]?.getD 0) edge.2 acc) accumulated,
      property edge.1 := by
  induction bundles generalizing accumulated with
  | nil => exact old
  | cons edge rest ih =>
      apply ih
      · intro e he
        exact mapped e (by simp [he])
      · exact bundleKeys_addCount property _ _ _ (mapped edge (by simp)) old
theorem referenceMap_keys (property : Nat → Prop) (mapping : Array Nat) (node : Node)
    (mapped : ∀ edge ∈ node.incoming, property (mapping[edge.1]?.getD 0)) :
    ∀ edge ∈ (referenceMap mapping node).incoming, property edge.1 :=
  bundleKeys_reindex property mapping node.incoming [] mapped (by simp)
def Ready (vista : Vista) (node : Node) : Prop :=
  node.level = 0 ∨
    ∃ parent, node.parent = some parent ∧ parent < vista.nodes.size ∧
      (vista.node parent).level + 1 = node.level ∧
      ∀ edge ∈ node.incoming,
        edge.1 < vista.nodes.size ∧ (vista.node edge.1).level + 1 = node.level
theorem wellFormed_push (vista : Vista) (node : Node)
    (wellFormed : WellFormed vista) (ready : Ready vista node) :
    WellFormed ⟨vista.nodes.push node, vista.bottom⟩ := by
  intro i hi
  have hib : i ≤ vista.nodes.size := Nat.le_of_lt_succ (by simpa only [Array.size_push] using hi)
  rcases lt_or_eq_of_le hib with hlt | rfl
  · rw [node_push_old _ _ _ _ hlt]
    rcases wellFormed i hlt with hz | ⟨p, hp, hpi, hpl, incoming⟩
    · exact Or.inl hz
    · right
      refine ⟨p, hp, hpi, ?_, ?_⟩
      · simpa only [node_push_old _ _ _ _ (hpi.trans hlt)] using hpl
      · intro edge he
        obtain ⟨hei, hel⟩ := incoming edge he
        exact ⟨hei, by simpa only [node_push_old _ _ _ _ (hei.trans hlt)] using hel⟩
  · rw [node_push_last]
    rcases ready with hz | ⟨p, hp, hpi, hpl, incoming⟩
    · exact Or.inl hz
    · right
      refine ⟨p, hp, hpi, ?_, ?_⟩
      · simpa only [node_push_old _ _ _ _ hpi] using hpl
      · intro edge he
        obtain ⟨hei, hel⟩ := incoming edge he
        exact ⟨hei, by simpa only [node_push_old _ _ _ _ hei] using hel⟩
theorem intern_wellFormed (nodes : Array Node) (node : Node)
    (wellFormed : WellFormed ⟨nodes, 0⟩) (ready : Ready ⟨nodes, 0⟩ node) :
    WellFormed ⟨(intern nodes node).1, 0⟩ := by
  unfold intern
  split
  · exact wellFormed
  · exact wellFormed_push ⟨nodes, 0⟩ node wellFormed ready
theorem referenceMap_ready (source target : Vista) (mapping : Array Nat) (node : Node)
    (ready : Ready source node) (relabels : Relabels source target mapping)
    (bounded : ∀ i, i < source.nodes.size → mapping[i]?.getD 0 < target.nodes.size) :
    Ready target (referenceMap mapping node) := by
  rcases ready with hz | ⟨p, hp, hpi, hpl, incoming⟩
  · exact Or.inl hz
  · right
    have levelEqual (i : Nat) (hi : i < source.nodes.size) :
        (target.node (mapping[i]?.getD 0)).level = (source.node i).level :=
      by simpa only [referenceMap] using congrArg Node.level (relabels i hi)
    refine ⟨mapping[p]?.getD 0, ?_, bounded p hpi, ?_, ?_⟩
    · simp only [referenceMap, hp, Option.map_some]
    · simpa only [referenceMap, levelEqual p hpi] using hpl
    · change ∀ edge ∈ (referenceMap mapping node).incoming,
        edge.1 < target.nodes.size ∧ (target.node edge.1).level + 1 = node.level
      apply referenceMap_keys (fun i => i < target.nodes.size ∧
        (target.node i).level + 1 = node.level) mapping node
      intro edge he
      obtain ⟨hei, hel⟩ := incoming edge he
      exact ⟨bounded _ hei, by simpa only [levelEqual _ hei] using hel⟩
theorem wellFormed_of_push (nodes : Array Node) (node : Node) (bottom : Nat)
    (wellFormed : WellFormed ⟨nodes.push node, bottom⟩) :
    WellFormed ⟨nodes, bottom⟩ ∧ Ready ⟨nodes, bottom⟩ node := by
  constructor
  · intro i hi
    have entry := wellFormed i (by simpa only [Array.size_push] using Nat.lt_succ_of_lt hi)
    rw [node_push_old _ _ _ _ hi] at entry
    rcases entry with hz | ⟨p, hp, hpi, hpl, incoming⟩
    · exact Or.inl hz
    · right
      refine ⟨p, hp, hpi, ?_, ?_⟩
      · simpa only [node_push_old _ _ _ _ (hpi.trans hi)] using hpl
      · intro edge he
        obtain ⟨hei, hel⟩ := incoming edge he
        exact ⟨hei, by simpa only [node_push_old _ _ _ _ (hei.trans hi)] using hel⟩
  · have entry := wellFormed nodes.size (by simp)
    rw [node_push_last] at entry
    rcases entry with hz | ⟨p, hp, hpi, hpl, incoming⟩
    · exact Or.inl hz
    · right
      refine ⟨p, hp, hpi, ?_, ?_⟩
      · simpa only [node_push_old _ _ _ _ hpi] using hpl
      · intro edge he
        obtain ⟨hei, hel⟩ := incoming edge he
        exact ⟨hei, by simpa only [node_push_old _ _ _ _ hei] using hel⟩
theorem importVista_wellFormed (pool : Array Node) (source : Vista)
    (poolWellFormed : WellFormed ⟨pool, 0⟩) (sourceWellFormed : WellFormed source)
    (topological : Topological source) :
    WellFormed ⟨(importVista pool source).1, 0⟩ := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn with
  | nil => exact poolWellFormed
  | append_singleton nodes node ih =>
      let previous : Vista := ⟨⟨nodes⟩, bottom⟩
      have pushed : (⟨nodes ++ [node]⟩ : Array Node) = previous.nodes.push node := by
        apply Array.ext'
        simp [previous]
      rw [pushed] at sourceWellFormed topological ⊢
      have oldTopo : Topological previous := by
        intro i hi
        have h := topological i (by simpa only [Array.size_push] using Nat.lt_succ_of_lt hi)
        simpa only [node_push_old _ _ _ _ hi] using h
      obtain ⟨oldWellFormed, ready⟩ := wellFormed_of_push _ _ _ sourceWellFormed
      have beforeWellFormed := ih oldWellFormed oldTopo
      have beforeCorrect := importVista_correct pool previous oldTopo
      rw [importVista_push]
      exact intern_wellFormed _ _ beforeWellFormed
        (referenceMap_ready previous _ _ node ready beforeCorrect.2.2.2 beforeCorrect.2.2.1)
theorem importVista_preserves_pool (pool : Vista) (source : Vista)
    (poolWellFormed : WellFormed pool) (topological : Topological source)
    (index : Nat) (inside : index < pool.nodes.size) :
    decodeNode ⟨(importVista pool.nodes source).1, 0⟩ (pool.node index).level index =
      decodeNode pool (pool.node index).level index :=
  decodeNode_eq_of_extends pool _ poolWellFormed
    (importVista_correct pool.nodes source topological).2.1 index inside
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
abbrev CanonicalState := Array Node × Array Nat
def canonicalInsert (source : Vista) (state : CanonicalState) (index : Nat) : CanonicalState :=
  let next := intern state.1 (referenceMap state.2 (source.node index))
  (next.1, state.2.set! index next.2)
def canonicalLevel (source : Vista) (state : CanonicalState) (level : Nat) : CanonicalState :=
  let ordered := (levelNodes source level).mergeSort (fun i j =>
    lexLE (referenceMap state.2 (source.node i)).key
      (referenceMap state.2 (source.node j)).key)
  ordered.foldl (canonicalInsert source) state
def canonicalState (source : Vista) : CanonicalState :=
  (List.range (source.nodes.foldl (fun n node => max n node.level) 0 + 1)).foldl
    (canonicalLevel source) (#[], Array.replicate source.nodes.size 0)
theorem canonicalize_eq_fold (source : Vista) :
    canonicalize source = ⟨(canonicalState source).1,
      (canonicalState source).2[source.bottom]?.getD 0⟩ := by
  simp only [canonicalize, List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl
def ReferencesIn (node : Node) (done : Finset Nat) : Prop :=
  (∀ parent, node.parent = some parent → parent ∈ done) ∧
    ∀ edge ∈ node.incoming, edge.1 ∈ done
structure StateMaps (source : Vista) (done : Finset Nat) (state : CanonicalState) : Prop where
  mapSize : state.2.size = source.nodes.size
  inside : ∀ i ∈ done, i < source.nodes.size
  bounded : ∀ i ∈ done, state.2[i]?.getD 0 < state.1.size
  relabels : ∀ i ∈ done,
    (Vista.mk state.1 0).node (state.2[i]?.getD 0) = referenceMap state.2 (source.node i)
  closed : ∀ i ∈ done, ReferencesIn (source.node i) done
theorem referenceMap_set_ne (mapping : Array Nat) (index value : Nat) (node : Node)
    (parentNe : ∀ p, node.parent = some p → index ≠ p)
    (incomingNe : ∀ edge ∈ node.incoming, index ≠ edge.1) :
    referenceMap (mapping.set! index value) node = referenceMap mapping node := by
  apply referenceMap_congr
  · intro p hp
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      if_neg (parentNe p hp)]
  · intro edge he
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      if_neg (incomingNe edge he)]
theorem StateMaps.insert {source : Vista} {done : Finset Nat} {state : CanonicalState}
    (invariant : StateMaps source done state) (index : Nat)
    (inside : index < source.nodes.size) (fresh : index ∉ done)
    (references : ReferencesIn (source.node index) done) :
    StateMaps source (insert index done) (canonicalInsert source state index) := by
  let next := intern state.1 (referenceMap state.2 (source.node index))
  have mappingInside : index < state.2.size := by rw [invariant.mapSize]; exact inside
  have unchanged (i : Nat) (hi : i ∈ done) :
      (state.2.set! index next.2)[i]?.getD 0 = state.2[i]?.getD 0 := by
    have hne : index ≠ i := fun h => fresh (h ▸ hi)
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg hne]
  have current : (state.2.set! index next.2)[index]?.getD 0 = next.2 := by
    simp [mappingInside]
  have referenceUnchanged (node : Node) (hn : ReferencesIn node done) :
      referenceMap (state.2.set! index next.2) node = referenceMap state.2 node := by
    apply referenceMap_set_ne
    · intro p hp h
      exact fresh (h ▸ hn.1 p hp)
    · intro edge he h
      exact fresh (h ▸ hn.2 edge he)
  constructor
  · simpa only [canonicalInsert, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] using
      invariant.mapSize
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact inside
    · exact invariant.inside i hi
  · intro i hi
    change (state.2.set! index next.2)[i]?.getD 0 < next.1.size
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [current]
      exact intern_index_lt _ _
    · rw [unchanged i hi]
      exact (invariant.bounded i hi).trans_le (intern_size_le _ _)
  · intro i hi
    change (Vista.mk next.1 0).node ((state.2.set! index next.2)[i]?.getD 0) =
      referenceMap (state.2.set! index next.2) (source.node i)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [current, referenceUnchanged _ references]
      exact intern_node _ _
    · rw [unchanged i hi, referenceUnchanged _ (invariant.closed i hi)]
      exact (intern_extends _ _ _ (invariant.bounded i hi)).trans (invariant.relabels i hi)
  · intro i hi
    have hin : ReferencesIn (source.node i) done := by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact references
      · exact invariant.closed i hi
    exact ⟨fun p hp => Finset.mem_insert_of_mem (hin.1 p hp),
      fun edge he => Finset.mem_insert_of_mem (hin.2 edge he)⟩
theorem ReferencesIn.mono {node : Node} {left right : Finset Nat}
    (references : ReferencesIn node left) (included : left ⊆ right) : ReferencesIn node right :=
  ⟨fun p hp => included (references.1 p hp), fun edge he => included (references.2 edge he)⟩
theorem StateMaps.fold_independent {source : Vista} (order : List Nat)
    (distinct : order.Nodup) {done : Finset Nat} {state : CanonicalState}
    (invariant : StateMaps source done state)
    (inside : ∀ i ∈ order, i < source.nodes.size)
    (fresh : ∀ i ∈ order, i ∉ done)
    (references : ∀ i ∈ order, ReferencesIn (source.node i) done) :
    StateMaps source (order.toFinset ∪ done) (order.foldl (canonicalInsert source) state) := by
  induction order generalizing done state with
  | nil => simpa using invariant
  | cons i rest ih =>
      obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp distinct
      have next := invariant.insert i (inside i (by simp)) (fresh i (by simp))
        (references i (by simp))
      have result := ih distinct next
        (fun j hj => inside j (by simp [hj]))
        (by
          intro j hj h
          rcases Finset.mem_insert.mp h with h | h
          · exact notMem (h ▸ hj)
          · exact fresh j (by simp [hj]) h)
        (fun j hj => (references j (by simp [hj])).mono (Finset.subset_insert i done))
      simpa only [List.toFinset_cons, List.foldl_cons, Finset.insert_union,
        Finset.union_insert] using result
def lowerNodes (source : Vista) (level : Nat) : Finset Nat :=
  (Finset.range source.nodes.size).filter (fun i => (source.node i).level < level)
@[simp] theorem mem_lowerNodes (source : Vista) (level index : Nat) :
    index ∈ lowerNodes source level ↔ index < source.nodes.size ∧ (source.node index).level < level := by
  simp [lowerNodes]
@[simp] theorem lowerNodes_zero (source : Vista) : lowerNodes source 0 = ∅ := by
  simp [lowerNodes]
theorem lowerNodes_succ (source : Vista) (level : Nat) :
    lowerNodes source (level + 1) = (levelNodes source level).toFinset ∪ lowerNodes source level := by
  ext i
  simp only [mem_lowerNodes, Finset.mem_union, List.mem_toFinset, levelNodes,
    List.mem_filter, List.mem_range, beq_iff_eq]
  omega
theorem levelNodes_nodup (source : Vista) (level : Nat) :
    (levelNodes source level).Nodup := List.nodup_range.filter _
theorem references_lower_of_valid (source : Vista) (valid : source.valid = true)
    (index : Nat) (inside : index < source.nodes.size) :
    ReferencesIn (source.node index) (lowerNodes source (source.node index).level) := by
  have hn : nodeValid source index = true := by
    simp only [Vista.valid, Bool.and_eq_true] at valid
    exact List.all_eq_true.mp valid.1.1.2 index (List.mem_range.mpr inside)
  unfold nodeValid at hn
  dsimp only at hn
  by_cases hz : (source.node index).level = 0
  · simp only [beq_iff_eq, hz, if_true, Bool.and_eq_true,
      Option.isNone_iff_eq_none, List.isEmpty_iff] at hn
    constructor
    · intro parent hp
      rw [hn.1.1] at hp
      contradiction
    · intro edge he
      rw [hn.2] at he
      contradiction
  · obtain hzero | ⟨parent, hp, hpi, hpl, incoming⟩ := wellFormed_of_valid source valid index inside
    · exact False.elim (hz hzero)
    constructor
    · intro p hpp
      have heq : parent = p := Option.some.inj (hp.symm.trans hpp)
      subst p
      exact (mem_lowerNodes _ _ _).mpr ⟨hpi.trans inside, by omega⟩
    · intro edge he
      obtain ⟨hpi, hpl⟩ := incoming edge he
      exact (mem_lowerNodes _ _ _).mpr ⟨hpi.trans inside, by omega⟩
theorem StateMaps.level {source : Vista}
    (references : ∀ i, i < source.nodes.size →
      ReferencesIn (source.node i) (lowerNodes source (source.node i).level))
    (level : Nat) {state : CanonicalState}
    (invariant : StateMaps source (lowerNodes source level) state) :
    StateMaps source (lowerNodes source (level + 1)) (canonicalLevel source state level) := by
  let order := (levelNodes source level).mergeSort (fun i j =>
    lexLE (referenceMap state.2 (source.node i)).key (referenceMap state.2 (source.node j)).key)
  have member : ∀ i ∈ order, i < source.nodes.size ∧ (source.node i).level = level := by
    intro i hi
    simpa only [order, List.mem_mergeSort, levelNodes, List.mem_filter, List.mem_range,
      beq_iff_eq] using hi
  have result := invariant.fold_independent order ((levelNodes_nodup source level).mergeSort)
    (fun i hi => (member i hi).1)
    (by intro i hi hm; have a := member i hi; have b := (mem_lowerNodes _ _ _).mp hm; omega)
    (by
      intro i hi
      have h := references i (member i hi).1
      simpa only [(member i hi).2] using h)
  have orderSet : order.toFinset = (levelNodes source level).toFinset := by
    ext i
    simp only [List.mem_toFinset, order, List.mem_mergeSort]
  change StateMaps source (lowerNodes source (level + 1))
    (order.foldl (canonicalInsert source) state)
  simpa only [lowerNodes_succ, orderSet] using result
theorem canonicalState_prefix (source : Vista)
    (references : ∀ i, i < source.nodes.size →
      ReferencesIn (source.node i) (lowerNodes source (source.node i).level)) (levels : Nat) :
    StateMaps source (lowerNodes source levels)
      ((List.range levels).foldl (canonicalLevel source) (#[], Array.replicate source.nodes.size 0)) := by
  induction levels with
  | zero =>
      simp only [List.range_zero, List.foldl_nil, lowerNodes_zero]
      constructor
      · simp
      · simp
      · simp
      · simp
      · simp
  | succ levels ih =>
      simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        ih.level references levels
theorem node_level_le_max (source : Vista) (index : Nat) (inside : index < source.nodes.size) :
    (source.node index).level ≤ source.nodes.foldl (fun n node => max n node.level) 0 := by
  have bounds : ∀ (nodes : List Node) (start : Nat),
      start ≤ nodes.foldl (fun n node => max n node.level) start ∧
      ∀ node ∈ nodes, node.level ≤ nodes.foldl (fun n node => max n node.level) start := by
    intro nodes
    induction nodes with
    | nil => intro start; simp
    | cons node rest ih =>
        intro start
        have next := ih (max start node.level)
        refine ⟨(le_max_left _ _).trans next.1, ?_⟩
        intro other h
        rcases List.mem_cons.mp h with rfl | h
        · exact (le_max_right _ _).trans next.1
        · exact next.2 other h
  have member : source.node index ∈ source.nodes.toList := by
    simp only [Vista.node, Array.getElem?_eq_getElem inside, Option.getD_some]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem inside)
  simpa only [Array.foldl_toList] using (bounds source.nodes.toList 0).2 _ member
theorem canonicalState_correct_of_references (source : Vista)
    (references : ∀ i, i < source.nodes.size →
      ReferencesIn (source.node i) (lowerNodes source (source.node i).level)) :
    (canonicalState source).2.size = source.nodes.size ∧
    (∀ index, index < source.nodes.size →
      ((canonicalState source).2[index]?.getD 0) < (canonicalState source).1.size) ∧
    Relabels source ⟨(canonicalState source).1, 0⟩ (canonicalState source).2 := by
  have allMapped := canonicalState_prefix source references
    (source.nodes.foldl (fun n node => max n node.level) 0 + 1)
  have included (index : Nat) (inside : index < source.nodes.size) :
      index ∈ lowerNodes source (source.nodes.foldl (fun n node => max n node.level) 0 + 1) :=
    (mem_lowerNodes _ _ _).mpr ⟨inside, Nat.lt_succ_of_le (node_level_le_max source index inside)⟩
  exact ⟨allMapped.mapSize, fun i hi => allMapped.bounded i (included i hi),
    fun i hi => allMapped.relabels i (included i hi)⟩
theorem canonicalState_correct (source : Vista) (valid : source.valid = true) :
    (canonicalState source).2.size = source.nodes.size ∧
    (∀ index, index < source.nodes.size →
      ((canonicalState source).2[index]?.getD 0) < (canonicalState source).1.size) ∧
    Relabels source ⟨(canonicalState source).1, 0⟩ (canonicalState source).2 :=
  canonicalState_correct_of_references source (references_lower_of_valid source valid)
theorem canonicalize_relabels_of_references (source : Vista)
    (references : ∀ i, i < source.nodes.size →
      ReferencesIn (source.node i) (lowerNodes source (source.node i).level)) :
    Relabels source (canonicalize source) (canonicalState source).2 := by
  rw [canonicalize_eq_fold]
  exact (canonicalState_correct_of_references source references).2.2
theorem canonicalize_decode_of_references (source : Vista)
    (wellFormed : WellFormed source)
    (references : ∀ i, i < source.nodes.size →
      ReferencesIn (source.node i) (lowerNodes source (source.node i).level))
    (index : Nat) (inside : index < source.nodes.size) :
    decodeNode (canonicalize source) (source.node index).level
      ((canonicalState source).2[index]?.getD 0) = decodeNode source (source.node index).level index :=
  decodeNode_eq_of_relabels source _ _ wellFormed
    (canonicalize_relabels_of_references source references) index inside
theorem canonicalize_relabels (source : Vista) (valid : source.valid = true) :
    Relabels source (canonicalize source) (canonicalState source).2 := by
  rw [canonicalize_eq_fold]
  exact (canonicalState_correct source valid).2.2
theorem canonicalize_decode (source : Vista) (valid : source.valid = true)
    (index : Nat) (inside : index < source.nodes.size) :
    decodeNode (canonicalize source) (source.node index).level
      ((canonicalState source).2[index]?.getD 0) = decodeNode source (source.node index).level index :=
  decodeNode_eq_of_relabels source _ _ (wellFormed_of_valid source valid)
    (canonicalize_relabels source valid) index inside
theorem canonicalize_bottom_level (source : Vista) (valid : source.valid = true) :
    ((canonicalize source).node (canonicalize source).bottom).level =
      (source.node source.bottom).level := by
  have inside : source.bottom < source.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have h := congrArg Node.level (canonicalize_relabels source valid source.bottom inside)
  simpa only [canonicalize_eq_fold, referenceMap] using h
theorem canonicalize_bottom_history (source : Vista) (valid : source.valid = true) :
    decodeNode (canonicalize source) (source.node source.bottom).level (canonicalize source).bottom =
      source.denotes := by
  have inside : source.bottom < source.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  simpa only [canonicalize_eq_fold, Vista.denotes] using canonicalize_decode source valid source.bottom inside
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def AllNodes (property : Node → Prop) (nodes : Array Node) : Prop :=
  ∀ node ∈ nodes.toList, property node
theorem allNodes_iff (property : Node → Prop) (vista : Vista) :
    AllNodes property vista.nodes ↔ ∀ i, i < vista.nodes.size → property (vista.node i) := by
  constructor
  · intro h i hi
    apply h
    simp only [Vista.node, Array.getElem?_eq_getElem hi, Option.getD_some]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  · intro h node hn
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hn)
    simpa only [Vista.node, Array.getElem?_eq_getElem hi, Option.getD_some] using h i hi
theorem allNodes_push (property : Node → Prop) (nodes : Array Node) (node : Node)
    (old : AllNodes property nodes) (current : property node) :
    AllNodes property (nodes.push node) := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact old x hx
  · exact current
theorem intern_allNodes (property : Node → Prop) (nodes : Array Node) (node : Node)
    (old : AllNodes property nodes) (current : property node) :
    AllNodes property (intern nodes node).1 := by
  unfold intern
  split
  · exact old
  · exact allNodes_push property nodes node old current
theorem importVista_allNodes (property : Node → Prop)
    (referenceStable : ∀ mapping node, property node → property (referenceMap mapping node))
    (pool : Array Node) (source : Vista) (old : AllNodes property pool)
    (current : AllNodes property source.nodes) :
    AllNodes property (importVista pool source).1 := by
  have aux (nodes : List Node) : ∀ state : Array Node × Array Nat,
      AllNodes property state.1 → (∀ node ∈ nodes, property node) →
      AllNodes property (nodes.foldl (fun state node =>
        let next := intern state.1 (referenceMap state.2 node)
        (next.1, state.2.push next.2)) state).1 := by
    induction nodes with
    | nil => intro state h _; exact h
    | cons node rest ih =>
        intro state h hnodes
        exact ih _ (intern_allNodes property _ _ h (referenceStable _ _ (hnodes node (by simp))))
          (fun n hn => hnodes n (by simp [hn]))
  unfold importVista
  rw [← Array.foldl_toList]
  exact aux source.nodes.toList (pool, #[]) old current
def BaseCleanNode (node : Node) : Prop :=
  node.level = 0 → node.parent = none ∧ node.incoming = []
def BaseClean (vista : Vista) : Prop := AllNodes BaseCleanNode vista.nodes
theorem baseClean_of_valid (vista : Vista) (valid : vista.valid = true) : BaseClean vista := by
  apply (allNodes_iff BaseCleanNode vista).mpr
  intro i hi hz
  have hn : nodeValid vista i = true := by
    simp only [Vista.valid, Bool.and_eq_true] at valid
    exact List.all_eq_true.mp valid.1.1.2 i (List.mem_range.mpr hi)
  simp only [nodeValid, hz, beq_self_eq_true, if_true, Bool.and_eq_true,
    Option.isNone_iff_eq_none, List.isEmpty_iff] at hn
  exact ⟨hn.1.1, hn.2⟩
theorem referenceMap_baseClean (mapping : Array Nat) (node : Node)
    (clean : BaseCleanNode node) : BaseCleanNode (referenceMap mapping node) := by
  intro hz
  obtain ⟨parent, incoming⟩ := clean hz
  simp only [referenceMap, parent, incoming, Option.map_none, List.foldl_nil, and_self]
theorem importVista_baseClean (pool : Array Node) (source : Vista)
    (old : BaseClean ⟨pool, 0⟩) (current : BaseClean source) :
    BaseClean ⟨(importVista pool source).1, 0⟩ :=
  importVista_allNodes BaseCleanNode referenceMap_baseClean pool source old current
theorem references_lower_of_structure (vista : Vista) (wellFormed : WellFormed vista)
    (clean : BaseClean vista) (i : Nat) (hi : i < vista.nodes.size) :
    ReferencesIn (vista.node i) (lowerNodes vista (vista.node i).level) := by
  rcases wellFormed i hi with hz | ⟨p, hp, hpi, hpl, incoming⟩
  · obtain ⟨parent, incoming⟩ := (allNodes_iff _ _).mp clean i hi hz
    constructor
    · intro p hp
      rw [parent] at hp
      contradiction
    · intro edge he
      rw [incoming] at he
      contradiction
  · constructor
    · intro q hq
      have heq : p = q := Option.some.inj (hp.symm.trans hq)
      subst q
      exact (mem_lowerNodes _ _ _).mpr ⟨hpi.trans hi, by omega⟩
    · intro edge he
      obtain ⟨hei, hel⟩ := incoming edge he
      exact (mem_lowerNodes _ _ _).mpr ⟨hei.trans hi, by omega⟩
theorem canonicalize_decode_of_structure (vista : Vista)
    (wellFormed : WellFormed vista) (clean : BaseClean vista)
    (i : Nat) (hi : i < vista.nodes.size) :
    decodeNode (canonicalize vista) (vista.node i).level
      ((canonicalState vista).2[i]?.getD 0) = decodeNode vista (vista.node i).level i :=
  canonicalize_decode_of_references vista wellFormed
    (references_lower_of_structure vista wellFormed clean) i hi
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def Sparse (bundles : List (Nat × Nat)) : Prop :=
  bundles.Pairwise (fun a b => a.1 < b.1) ∧ ∀ edge ∈ bundles, 0 < edge.2
theorem sparse_of_countsSorted (bundles : List (Nat × Nat)) (sorted : countsSorted bundles = true) :
    Sparse bundles := by
  induction bundles with
  | nil => simp [Sparse]
  | cons edge rest ih =>
      simp only [countsSorted, Bool.and_eq_true, decide_eq_true_eq] at sorted
      have tail := ih sorted.2
      refine ⟨List.pairwise_cons.mpr ⟨?_, tail.1⟩, ?_⟩
      · cases rest with
        | nil => simp
        | cons next tailNodes =>
            have first : edge.1 < next.1 := by simpa using sorted.1.2
            intro other ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact first
            · exact first.trans ((List.pairwise_cons.mp tail.1).1 other ho)
      · intro other ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact sorted.1.1
        · exact tail.2 other ho
def bundleCount (key : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, c) :: rest => (if i = key then c else 0) + bundleCount key rest
theorem bundleCount_zero (key : Nat) (bundles : List (Nat × Nat))
    (absent : ∀ edge ∈ bundles, edge.1 ≠ key) : bundleCount key bundles = 0 := by
  induction bundles with
  | nil => rfl
  | cons edge rest ih =>
      simp only [bundleCount, if_neg (absent edge (by simp)), zero_add]
      exact ih (fun e he => absent e (by simp [he]))
theorem bundleCount_head (key count : Nat) (rest : List (Nat × Nat))
    (sparse : Sparse ((key, count) :: rest)) :
    bundleCount key ((key, count) :: rest) = count := by
  have absent : ∀ edge ∈ rest, edge.1 ≠ key := by
    intro edge he
    exact Nat.ne_of_gt ((List.pairwise_cons.mp sparse.1).1 edge he)
  simp only [bundleCount, if_true, bundleCount_zero key rest absent, add_zero]
theorem sparse_tail (edge : Nat × Nat) (rest : List (Nat × Nat))
    (sparse : Sparse (edge :: rest)) : Sparse rest :=
  ⟨(List.pairwise_cons.mp sparse.1).2, fun e he => sparse.2 e (by simp [he])⟩
theorem sparse_eq_of_counts (left right : List (Nat × Nat))
    (leftSparse : Sparse left) (rightSparse : Sparse right)
    (counts : ∀ key, bundleCount key left = bundleCount key right) : left = right := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => rfl
      | cons edge rest =>
          have positive := rightSparse.2 edge (by simp)
          have zero := counts edge.1
          rw [bundleCount_head _ _ _ rightSparse] at zero
          change 0 = edge.2 at zero
          omega
  | cons edge rest ih =>
      rcases edge with ⟨i, c⟩
      cases right with
      | nil =>
          have positive := leftSparse.2 (i, c) (by simp)
          have zero := counts i
          rw [bundleCount_head _ _ _ leftSparse] at zero
          change c = 0 at zero
          omega
      | cons edge tail =>
          rcases edge with ⟨j, d⟩
          have keyEqual : i = j := by
            by_contra neq
            rcases lt_or_gt_of_ne neq with hij | hji
            · have absent : ∀ edge ∈ (j, d) :: tail, edge.1 ≠ i := by
                intro e he
                rcases List.mem_cons.mp he with rfl | he
                · exact Nat.ne_of_gt hij
                · exact Nat.ne_of_gt (hij.trans ((List.pairwise_cons.mp rightSparse.1).1 e he))
              have positive := leftSparse.2 (i, c) (by simp)
              have zero := counts i
              rw [bundleCount_head _ _ _ leftSparse, bundleCount_zero _ _ absent] at zero
              omega
            · have absent : ∀ edge ∈ (i, c) :: rest, edge.1 ≠ j := by
                intro e he
                rcases List.mem_cons.mp he with rfl | he
                · exact Nat.ne_of_gt hji
                · exact Nat.ne_of_gt (hji.trans ((List.pairwise_cons.mp leftSparse.1).1 e he))
              have positive := rightSparse.2 (j, d) (by simp)
              have zero := counts j
              rw [bundleCount_zero _ _ absent, bundleCount_head _ _ _ rightSparse] at zero
              omega
          subst j
          have countEqual : c = d := by
            simpa only [bundleCount_head _ _ _ leftSparse, bundleCount_head _ _ _ rightSparse] using counts i
          subst d
          congr 1
          apply ih tail (sparse_tail _ _ leftSparse) (sparse_tail _ _ rightSparse)
          intro key
          have h := counts key
          simp only [bundleCount] at h
          exact Nat.add_left_cancel h
theorem bundleMessages_count {α : Type} [DecidableEq α] (value : Nat → α)
    (key : Nat) (bundles : List (Nat × Nat))
    (separates : ∀ edge ∈ bundles, value edge.1 = value key ↔ edge.1 = key) :
    (bundleMessages value bundles).count (value key) = bundleCount key bundles := by
  induction bundles with
  | nil => simp [bundleMessages, bundleCount]
  | cons edge rest ih =>
      rw [bundleMessages_cons, Multiset.count_add, Multiset.count_replicate,
        ih (fun e he => separates e (by simp [he]))]
      have heq := separates edge (by simp)
      simp only [bundleCount, heq]
theorem bundleMessages_eq_implies_bundles_eq {α : Type} (value : Nat → α)
    (left right : List (Nat × Nat)) (leftSparse : Sparse left) (rightSparse : Sparse right)
    (injective : ∀ i ∈ left ++ right, ∀ j ∈ left ++ right, value i.1 = value j.1 → i.1 = j.1)
    (equal : bundleMessages value left = bundleMessages value right) : left = right := by
  classical
  apply sparse_eq_of_counts left right leftSparse rightSparse
  intro key
  by_cases present : ∃ edge ∈ left ++ right, edge.1 = key
  · obtain ⟨edge, he, rfl⟩ := present
    have separatesLeft : ∀ e ∈ left, value e.1 = value edge.1 ↔ e.1 = edge.1 := by
      intro e hm
      exact ⟨injective e (List.mem_append_left _ hm) edge he, fun h => congrArg value h⟩
    have separatesRight : ∀ e ∈ right, value e.1 = value edge.1 ↔ e.1 = edge.1 := by
      intro e hm
      exact ⟨injective e (List.mem_append_right _ hm) edge he, fun h => congrArg value h⟩
    simpa only [bundleMessages_count value edge.1 left separatesLeft,
      bundleMessages_count value edge.1 right separatesRight] using
      congrArg (Multiset.count (value edge.1)) equal
  · have absent : ∀ edge ∈ left ++ right, edge.1 ≠ key := by
      simpa only [not_exists, not_and] using present
    rw [bundleCount_zero key left (fun e he => absent e (List.mem_append_left _ he)),
      bundleCount_zero key right (fun e he => absent e (List.mem_append_right _ he))]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem eraseDups_sublist_nodup {α : Type} [BEq α] [LawfulBEq α] (list : List α) :
    list.eraseDups.Sublist list ∧ list.eraseDups.Nodup := by
  generalize hn : list.length = length
  induction length using Nat.strong_induction_on generalizing list with
  | h length ih =>
      cases list with
      | nil => simp
      | cons a rest =>
          let filtered := rest.filter (fun b => !b == a)
          have less : filtered.length < length := by
            change (rest.filter (fun b => !b == a)).length < length
            have le := List.length_filter_le (fun b => !b == a) rest
            simp only [List.length_cons] at hn
            omega
          have tail := ih filtered.length less filtered rfl
          rw [List.eraseDups_cons]
          refine ⟨(tail.1.trans (List.filter_sublist)).cons_cons a, List.nodup_cons.mpr ⟨?_, tail.2⟩⟩
          intro ha
          have hf := List.mem_eraseDups.mp ha
          simp only [List.mem_filter, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
            and_false] at hf
theorem nodes_nodup_of_valid (vista : Vista) (valid : vista.valid = true) : vista.nodes.toList.Nodup := by
  have properties := eraseDups_sublist_nodup vista.nodes.toList
  have equal : vista.nodes.toList.eraseDups = vista.nodes.toList := by
    apply properties.1.eq_of_length
    simp only [Vista.valid, Bool.and_eq_true, beq_iff_eq] at valid
    simpa only [Array.length_toList] using valid.1.2
  rw [← equal]
  exact properties.2
theorem node_index_injective (vista : Vista) (valid : vista.valid = true)
    (i j : Nat) (hi : i < vista.nodes.size) (hj : j < vista.nodes.size)
    (equal : vista.node i = vista.node j) : i = j := by
  apply (nodes_nodup_of_valid vista valid).getElem_inj_iff.mp
  change vista.nodes[i] = vista.nodes[j]
  simpa only [Vista.node, Array.getElem?_eq_getElem hi,
    Array.getElem?_eq_getElem hj, Option.getD_some] using equal
theorem nodeValid_of_valid (vista : Vista) (valid : vista.valid = true)
    (i : Nat) (hi : i < vista.nodes.size) : nodeValid vista i = true := by
  simp only [Vista.valid, Bool.and_eq_true] at valid
  exact List.all_eq_true.mp valid.1.1.2 i (List.mem_range.mpr hi)
theorem nodeValid_zero (vista : Vista) (i : Nat) (valid : nodeValid vista i = true)
    (zero : (vista.node i).level = 0) :
    (vista.node i).parent = none ∧ (vista.node i).degree = 0 ∧ (vista.node i).incoming = [] := by
  simpa only [nodeValid, zero, beq_self_eq_true, if_true, Bool.and_eq_true,
    Option.isNone_iff_eq_none, beq_iff_eq, List.isEmpty_iff, and_assoc] using valid
theorem nodeValid_positive (vista : Vista) (i : Nat) (valid : nodeValid vista i = true)
    (positive : (vista.node i).level ≠ 0) :
    ∃ p, (vista.node i).parent = some p ∧ p < i ∧
      (vista.node p).level + 1 = (vista.node i).level ∧
      (vista.node p).leader = (vista.node i).leader ∧
      countsSorted (vista.node i).incoming = true ∧
      ∀ edge ∈ (vista.node i).incoming,
        edge.1 < i ∧ (vista.node edge.1).level + 1 = (vista.node i).level := by
  unfold nodeValid at valid
  dsimp only at valid
  simp only [beq_iff_eq, positive, if_false] at valid
  cases hp : (vista.node i).parent with
  | none => simp [hp] at valid
  | some p =>
      simp only [hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at valid
      exact ⟨p, rfl, valid.1.1.1.1, valid.1.1.1.2, valid.1.1.2, valid.1.2,
        fun edge he => by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          using List.all_eq_true.mp valid.2 edge he⟩
theorem node_eq_of_fields (a b : Node)
    (level : a.level = b.level) (parent : a.parent = b.parent)
    (leader : a.leader = b.leader) (degree : a.degree = b.degree)
    (incoming : a.incoming = b.incoming) : a = b := by
  cases a
  cases b
  simp_all
theorem decodeNode_injective (vista : Vista) (valid : vista.valid = true)
    (depth i j : Nat) (hi : i < vista.nodes.size) (hj : j < vista.nodes.size)
    (li : (vista.node i).level = depth) (lj : (vista.node j).level = depth)
    (equal : decodeNode vista depth i = decodeNode vista depth j) : i = j := by
  induction depth generalizing i j with
  | zero =>
      obtain ⟨pi, di, mi⟩ := nodeValid_zero vista i (nodeValid_of_valid vista valid i hi) li
      obtain ⟨pj, dj, mj⟩ := nodeValid_zero vista j (nodeValid_of_valid vista valid j hj) lj
      apply node_index_injective vista valid i j hi hj
      exact node_eq_of_fields _ _ (li.trans lj.symm) (pi.trans pj.symm) equal
        (di.trans dj.symm) (mi.trans mj.symm)
  | succ depth ih =>
      obtain ⟨pi, hpi, hip, lip, leaderi, sortedi, incomingi⟩ :=
        nodeValid_positive vista i (nodeValid_of_valid vista valid i hi) (by omega)
      obtain ⟨pj, hpj, hjp, ljp, leaderj, sortedj, incomingj⟩ :=
        nodeValid_positive vista j (nodeValid_of_valid vista valid j hj) (by omega)
      have parentEqual : pi = pj := by
        apply ih pi pj (hip.trans hi) (hjp.trans hj) (by omega) (by omega)
        simpa only [decodeNode, hpi, hpj, Option.getD_some] using congrArg Prod.fst equal
      have degreeEqual : (vista.node i).degree = (vista.node j).degree :=
        congrArg (fun h : Counting.FullHistory (depth + 1) => h.2.1) equal
      have messagesEqual : bundleMessages (decodeNode vista depth) (vista.node i).incoming =
          bundleMessages (decodeNode vista depth) (vista.node j).incoming :=
        congrArg (fun h : Counting.FullHistory (depth + 1) => h.2.2) equal
      have bundlesEqual : (vista.node i).incoming = (vista.node j).incoming := by
        apply bundleMessages_eq_implies_bundles_eq (decodeNode vista depth) _ _
          (sparse_of_countsSorted _ sortedi) (sparse_of_countsSorted _ sortedj) _ messagesEqual
        have bounds : ∀ e ∈ (vista.node i).incoming ++ (vista.node j).incoming,
            e.1 < vista.nodes.size ∧ (vista.node e.1).level = depth := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · obtain ⟨hei, hel⟩ := incomingi e he
            exact ⟨hei.trans hi, by omega⟩
          · obtain ⟨hei, hel⟩ := incomingj e he
            exact ⟨hei.trans hj, by omega⟩
        intro e he f hf historiesEqual
        exact ih e.1 f.1 (bounds e he).1 (bounds f hf).1 (bounds e he).2 (bounds f hf).2 historiesEqual
      apply node_index_injective vista valid i j hi hj
      exact node_eq_of_fields _ _ (li.trans lj.symm) (by rw [hpi, hpj, parentEqual])
        (leaderi.symm.trans ((congrArg (fun p => (vista.node p).leader) parentEqual).trans leaderj))
        degreeEqual bundlesEqual
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def markIncoming (seen : Array Bool) (incoming : List (Nat × Nat)) : Array Bool :=
  incoming.foldl (fun (flags : Array Bool) (edge : Nat × Nat) => flags.set! edge.1 true) seen
def closeNode (vista : Vista) (seen : Array Bool) (i : Nat) : Array Bool :=
  if seen[i]?.getD false then
    let node := vista.node i
    let withParent := match node.parent with
      | none => seen
      | some p => seen.set! p true
    markIncoming withParent node.incoming
  else seen
def closureFold (vista : Vista) : Array Bool :=
  (List.range vista.nodes.size).foldl (fun flags _ =>
    (List.range vista.nodes.size).foldl (closeNode vista) flags)
    ((Array.replicate vista.nodes.size false).set! vista.bottom true)
set_option linter.auxLemma false in
theorem closure_eq_fold (vista : Vista) : closure vista = closureFold vista := by
  have step (i : Nat) (seen : Array Bool) :
      (if seen[i]?.getD false = true then
        closure.match_1 (fun _ => Id (ForInStep (Array Bool))) (vista.node i).parent
          (fun p => pure (ForInStep.yield
            ((vista.node i).incoming.foldl (fun (flags : Array Bool) (edge : Nat × Nat) =>
              flags.set! edge.1 true) (seen.set! p true))))
          (fun _ => pure (ForInStep.yield
            ((vista.node i).incoming.foldl (fun (flags : Array Bool) (edge : Nat × Nat) =>
              flags.set! edge.1 true) seen)))
      else pure (ForInStep.yield seen)) = pure (ForInStep.yield (closeNode vista seen i)) := by
    unfold closeNode markIncoming
    dsimp only
    split
    · cases (vista.node i).parent <;> rfl
    · rfl
  have body := funext (fun i => funext (step i))
  simp only [closure, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [body]
  simp only [List.forIn_pure_yield_eq_foldl, pure_bind]
  rfl
def Marked (property : Nat → Prop) (seen : Array Bool) : Prop :=
  ∀ i, seen[i]?.getD false = true → property i
theorem marked_set (property : Nat → Prop) (seen : Array Bool) (index : Nat)
    (old : Marked property seen) (current : property index) :
    Marked property (seen.set! index true) := by
  intro i hi
  by_cases eq : index = i
  · exact eq ▸ current
  · simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg eq] at hi
    exact old i hi
theorem markIncoming_preserves (property : Nat → Prop) (seen : Array Bool)
    (incoming : List (Nat × Nat)) (old : Marked property seen)
    (keys : ∀ edge ∈ incoming, property edge.1) : Marked property (markIncoming seen incoming) := by
  induction incoming generalizing seen with
  | nil => exact old
  | cons edge rest ih =>
      exact ih _ (marked_set property seen edge.1 old (keys edge (by simp)))
        (fun e he => keys e (by simp [he]))
theorem closeNode_preserves (property : Nat → Prop) (vista : Vista) (seen : Array Bool)
    (old : Marked property seen) (i : Nat)
    (parent : property i → ∀ p, (vista.node i).parent = some p → property p)
    (incoming : property i → ∀ edge ∈ (vista.node i).incoming, property edge.1) :
    Marked property (closeNode vista seen i) := by
  unfold closeNode
  split
  · rename_i hi
    have current := old i hi
    apply markIncoming_preserves property _ _ _ (incoming current)
    cases hp : (vista.node i).parent with
    | none => exact old
    | some p => exact marked_set property seen p old (parent current p hp)
  · exact old
theorem closure_marked (property : Nat → Prop) (vista : Vista)
    (bottom : property vista.bottom)
    (parent : ∀ i, i < vista.nodes.size → property i →
      ∀ p, (vista.node i).parent = some p → property p)
    (incoming : ∀ i, i < vista.nodes.size → property i →
      ∀ edge ∈ (vista.node i).incoming, property edge.1) :
    Marked property (closure vista) := by
  have onePass (order : List Nat) (inside : ∀ i ∈ order, i < vista.nodes.size)
      (seen : Array Bool) (marked : Marked property seen) :
      Marked property (order.foldl (closeNode vista) seen) := by
    induction order generalizing seen with
    | nil => exact marked
    | cons i rest ih =>
        exact ih (fun j hj => inside j (by simp [hj])) _
          (closeNode_preserves property vista seen marked i
            (parent i (inside i (by simp))) (incoming i (inside i (by simp))))
  have passes (order : List Nat) (seen : Array Bool) (marked : Marked property seen) :
      Marked property (order.foldl (fun flags _ =>
        (List.range vista.nodes.size).foldl (closeNode vista) flags) seen) := by
    induction order generalizing seen with
    | nil => exact marked
    | cons i rest ih =>
        exact ih _ (onePass _ (fun _ h => List.mem_range.mp h) seen marked)
  rw [closure_eq_fold]
  apply passes
  apply marked_set property _ vista.bottom _ bottom
  intro i hi
  simp only [Array.getElem?_replicate] at hi
  split at hi <;> simp_all
theorem markIncoming_size (seen : Array Bool) (incoming : List (Nat × Nat)) :
    (markIncoming seen incoming).size = seen.size := by
  induction incoming generalizing seen with
  | nil => rfl
  | cons edge rest ih =>
      exact (ih _).trans (by simp)
theorem closeNode_size (vista : Vista) (seen : Array Bool) (i : Nat) :
    (closeNode vista seen i).size = seen.size := by
  unfold closeNode
  split
  · rw [markIncoming_size]
    split <;> simp
  · rfl
theorem closure_size (vista : Vista) : (closure vista).size = vista.nodes.size := by
  have onePass (order : List Nat) (seen : Array Bool) :
      (order.foldl (closeNode vista) seen).size = seen.size := by
    induction order generalizing seen with
    | nil => rfl
    | cons i rest ih => exact (ih _).trans (closeNode_size vista seen i)
  have passes (order : List Nat) (seen : Array Bool) :
      (order.foldl (fun flags _ =>
        (List.range vista.nodes.size).foldl (closeNode vista) flags) seen).size = seen.size := by
    induction order generalizing seen with
    | nil => rfl
    | cons i rest ih => exact (ih _).trans (onePass _ seen)
  rw [closure_eq_fold]
  exact (passes _ _).trans (by simp)
theorem valid_nodes_induction (vista : Vista) (valid : vista.valid = true)
    (property : Nat → Prop) (bottom : property vista.bottom)
    (parent : ∀ i, i < vista.nodes.size → property i →
      ∀ p, (vista.node i).parent = some p → property p)
    (incoming : ∀ i, i < vista.nodes.size → property i →
      ∀ edge ∈ (vista.node i).incoming, property edge.1) :
    ∀ i, i < vista.nodes.size → property i := by
  have marked := closure_marked property vista bottom parent incoming
  have allMarked : (closure vista).all id = true := by
    simp only [Vista.valid, Bool.and_eq_true] at valid
    exact valid.2
  intro i hi
  apply marked i
  have hci : i < (closure vista).size := by rw [closure_size]; exact hi
  simp only [Array.all_eq_true] at allMarked
  have h := allMarked i hci
  simpa only [Array.getElem?_eq_getElem hci, Option.getD_some, id_eq] using h
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem decodeNode_bottom_irrel (nodes : Array Node) (left right depth : Nat) :
    decodeNode ⟨nodes, left⟩ depth = decodeNode ⟨nodes, right⟩ depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      funext i
      simp only [decodeNode, ih]
      rfl
abbrev MergeState := Array Node × List (Nat × Nat)
def mergeMessage (state : MergeState) (message : Vista × Nat) : MergeState :=
  let (next, mapping) := importVista state.1 message.1
  (next, addCount (mapping[message.1.bottom]?.getD 0) message.2 state.2)
theorem mergeMessage_eq : mergeMessage = fun state message =>
    ((importVista state.1 message.1).1,
      addCount ((importVista state.1 message.1).2[message.1.bottom]?.getD 0) message.2 state.2) := rfl
def rawUpdate (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat) : Vista :=
  let start := importVista #[] old
  let ownBottom := start.2[old.bottom]?.getD 0
  let merged := received.foldl mergeMessage (start.1, [])
  let node : Node := ⟨(old.node old.bottom).level + 1, some ownBottom,
    (old.node old.bottom).leader, outdegree, merged.2⟩
  ⟨merged.1.push node, merged.1.size⟩
def IncomingAt (depth : Nat) (state : MergeState) : Prop :=
  ∀ edge ∈ state.2, edge.1 < state.1.size ∧ ((Vista.mk state.1 0).node edge.1).level = depth
structure PoolInvariant (depth : Nat) (state : MergeState) : Prop where
  wellFormed : WellFormed ⟨state.1, 0⟩
  baseClean : BaseClean ⟨state.1, 0⟩
  incomingAt : IncomingAt depth state
def receivedHistories (depth : Nat) (received : List (Vista × Nat)) : Multiset (Counting.FullHistory depth) :=
  (received.map (fun message =>
    Multiset.replicate message.2 (decodeNode message.1 depth message.1.bottom))).sum
theorem Extends.trans {a b c : Vista} (ab : Extends a b) (bc : Extends b c)
    (size : a.nodes.size ≤ b.nodes.size) : Extends a c := by
  intro i hi
  exact (bc i (hi.trans_le size)).trans (ab i hi)
theorem bundleMessages_eq_of_extends (depth : Nat) (before after : MergeState)
    (invariant : PoolInvariant depth before)
    (extension : Extends ⟨before.1, 0⟩ ⟨after.1, 0⟩) :
    bundleMessages (decodeNode ⟨after.1, 0⟩ depth) before.2 =
      bundleMessages (decodeNode ⟨before.1, 0⟩ depth) before.2 := by
  apply bundleMessages_congr
  intro edge he
  obtain ⟨inside, level⟩ := invariant.incomingAt edge he
  have h := decodeNode_eq_of_extends ⟨before.1, 0⟩ ⟨after.1, 0⟩
    invariant.wellFormed extension edge.1 inside
  rw [level] at h
  exact h
structure MergeCorrect (depth : Nat) (before after : MergeState)
    (messages : Multiset (Counting.FullHistory depth)) : Prop where
  invariant : PoolInvariant depth after
  size : before.1.size ≤ after.1.size
  extension : Extends ⟨before.1, 0⟩ ⟨after.1, 0⟩
  messages : bundleMessages (decodeNode ⟨after.1, 0⟩ depth) after.2 =
    bundleMessages (decodeNode ⟨before.1, 0⟩ depth) before.2 + messages
theorem mergeMessage_correct (depth : Nat) (before : MergeState)
    (invariant : PoolInvariant depth before) (message : Vista × Nat)
    (valid : message.1.valid = true) (level : (message.1.node message.1.bottom).level = depth) :
    MergeCorrect depth before (mergeMessage before message)
      (Multiset.replicate message.2 (decodeNode message.1 depth message.1.bottom)) := by
  let imported := importVista before.1 message.1
  let index := imported.2[message.1.bottom]?.getD 0
  let after := mergeMessage before message
  have inside : message.1.bottom < message.1.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have correct := importVista_correct before.1 message.1 (topological_of_valid _ valid)
  have bounded : index < imported.1.size := correct.2.2.1 message.1.bottom inside
  have nodeLevel : ((Vista.mk imported.1 0).node index).level = depth := by
    have h := congrArg Node.level (correct.2.2.2 message.1.bottom inside)
    simpa only [referenceMap, level] using h
  have wf : WellFormed ⟨imported.1, 0⟩ := importVista_wellFormed _ _ invariant.wellFormed
    (wellFormed_of_valid _ valid) (topological_of_valid _ valid)
  have incoming : IncomingAt depth after := by
    apply bundleKeys_addCount (fun i => i < imported.1.size ∧
      ((Vista.mk imported.1 0).node i).level = depth) index message.2 before.2
    · exact ⟨bounded, nodeLevel⟩
    · intro edge he
      obtain ⟨hei, hel⟩ := invariant.incomingAt edge he
      exact ⟨hei.trans_le correct.1, by rw [correct.2.1 edge.1 hei]; exact hel⟩
  refine ⟨⟨wf, importVista_baseClean _ _ invariant.baseClean (baseClean_of_valid _ valid),
    incoming⟩, correct.1, correct.2.1, ?_⟩
  change bundleMessages (decodeNode ⟨imported.1, 0⟩ depth)
    (addCount index message.2 before.2) = _
  rw [bundleMessages_addCount]
  have nodeHistory : decodeNode ⟨imported.1, 0⟩ depth index =
      decodeNode message.1 depth message.1.bottom := by
    have h := importVista_decode before.1 message.1 valid message.1.bottom inside
    rw [level] at h
    exact h
  rw [nodeHistory, bundleMessages_eq_of_extends depth before (imported.1, []) invariant correct.2.1]
  exact add_comm _ _
theorem MergeCorrect.trans {depth : Nat} {before middle after : MergeState}
    {first second : Multiset (Counting.FullHistory depth)}
    (left : MergeCorrect depth before middle first)
    (right : MergeCorrect depth middle after second) :
    MergeCorrect depth before after (first + second) := by
  refine ⟨right.invariant, left.size.trans right.size,
    left.extension.trans right.extension left.size, ?_⟩
  rw [right.messages, left.messages, add_assoc]
theorem mergeMessages_correct (depth : Nat) (received : List (Vista × Nat))
    (before : MergeState) (invariant : PoolInvariant depth before)
    (valid : ∀ message ∈ received, message.1.valid = true ∧
      (message.1.node message.1.bottom).level = depth) :
    MergeCorrect depth before (received.foldl mergeMessage before)
      (receivedHistories depth received) := by
  induction received generalizing before with
  | nil =>
      refine ⟨invariant, le_rfl, fun _ _ => rfl, ?_⟩
      simp [receivedHistories]
  | cons message rest ih =>
      obtain ⟨validMessage, messageLevel⟩ := valid message (by simp)
      have first := mergeMessage_correct depth before invariant message validMessage messageLevel
      have remaining := ih _ first.invariant (fun m hm => valid m (by simp [hm]))
      simpa only [List.foldl_cons, receivedHistories, List.map_cons, List.sum_cons] using
        first.trans remaining
theorem rawUpdate_correct (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level) :
    WellFormed (rawUpdate old received outdegree) ∧
    BaseClean (rawUpdate old received outdegree) ∧
    ((rawUpdate old received outdegree).node (rawUpdate old received outdegree).bottom).level =
      (old.node old.bottom).level + 1 ∧
    decodeNode (rawUpdate old received outdegree) ((old.node old.bottom).level + 1)
      (rawUpdate old received outdegree).bottom =
      (old.denotes, outdegree, receivedHistories (old.node old.bottom).level received) := by
  let depth := (old.node old.bottom).level
  let start := importVista #[] old
  let ownBottom := start.2[old.bottom]?.getD 0
  let merged := received.foldl mergeMessage (start.1, [])
  let node : Node := ⟨depth + 1, some ownBottom, (old.node old.bottom).leader, outdegree, merged.2⟩
  let result : Vista := ⟨merged.1.push node, merged.1.size⟩
  have inside : old.bottom < old.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have imported := importVista_correct #[] old (topological_of_valid _ valid)
  have startWellFormed : WellFormed ⟨start.1, 0⟩ :=
    importVista_wellFormed #[] old (by intro i hi; simp at hi)
      (wellFormed_of_valid _ valid) (topological_of_valid _ valid)
  have startClean : BaseClean ⟨start.1, 0⟩ :=
    importVista_baseClean #[] old (by intro n hn; simp at hn) (baseClean_of_valid _ valid)
  have startInvariant : PoolInvariant depth (start.1, []) :=
    ⟨startWellFormed, startClean, by intro edge he; contradiction⟩
  have mergedCorrect := mergeMessages_correct depth received (start.1, []) startInvariant receivedValid
  have ownInside : ownBottom < start.1.size := imported.2.2.1 old.bottom inside
  have ownLevel : ((Vista.mk start.1 0).node ownBottom).level = depth := by
    simpa only [referenceMap] using congrArg Node.level (imported.2.2.2 old.bottom inside)
  have ownInsideMerged : ownBottom < merged.1.size := ownInside.trans_le mergedCorrect.size
  have ownLevelMerged : ((Vista.mk merged.1 0).node ownBottom).level = depth := by
    rw [mergedCorrect.extension ownBottom ownInside]
    exact ownLevel
  have ready : Ready ⟨merged.1, 0⟩ node := by
    right
    refine ⟨ownBottom, rfl, ownInsideMerged, ?_, ?_⟩
    · exact congrArg (· + 1) ownLevelMerged
    · intro edge he
      obtain ⟨hei, hel⟩ := mergedCorrect.invariant.incomingAt edge he
      exact ⟨hei, congrArg (· + 1) hel⟩
  have resultWellFormed : WellFormed result :=
    wellFormed_push ⟨merged.1, merged.1.size⟩ node mergedCorrect.invariant.wellFormed ready
  have resultClean : BaseClean result :=
    allNodes_push BaseCleanNode merged.1 node mergedCorrect.invariant.baseClean
      (by intro hz; simp only [node, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false] at hz)
  have resultLevel : (result.node result.bottom).level = depth + 1 := by
    rw [node_push_last]
  have extension : Extends ⟨merged.1, 0⟩ result := by
    intro i hi
    exact node_push_old _ _ _ _ hi
  have ownHistory : decodeNode result depth ownBottom = old.denotes := by
    have h1 := decodeNode_eq_of_extends ⟨merged.1, 0⟩ result mergedCorrect.invariant.wellFormed
      extension ownBottom ownInsideMerged
    rw [ownLevelMerged] at h1
    have h2 := decodeNode_eq_of_extends ⟨start.1, 0⟩ ⟨merged.1, 0⟩ startWellFormed
      mergedCorrect.extension ownBottom ownInside
    rw [ownLevel] at h2
    exact h1.trans (h2.trans (importVista_decode #[] old valid old.bottom inside))
  have incomingHistory : bundleMessages (decodeNode result depth) merged.2 =
      receivedHistories depth received := by
    have h := bundleMessages_eq_of_extends depth merged (result.nodes, [])
      mergedCorrect.invariant extension
    rw [decodeNode_bottom_irrel result.nodes 0 result.bottom depth] at h
    exact h.trans (by simpa only [bundleMessages_nil, zero_add] using mergedCorrect.messages)
  refine ⟨resultWellFormed, resultClean, resultLevel, ?_⟩
  change decodeNode result (depth + 1) result.bottom = _
  have resultNode : result.node result.bottom = node := node_push_last _ _ _
  simp only [decodeNode, resultNode, node, Option.getD_some]
  exact Prod.ext ownHistory (Prod.ext rfl incomingHistory)
theorem rawUpdate_bottom_lt (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat) :
    (rawUpdate old received outdegree).bottom < (rawUpdate old received outdegree).nodes.size := by
  simp only [rawUpdate, Array.size_push, Nat.lt_add_one]
theorem updateVista_defined (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (valid : old.valid = true)
    (receivedCheck : received.all (fun message => message.2 > 0 && message.1.valid &&
      (message.1.node message.1.bottom).level == (old.node old.bottom).level) = true) :
    updateVista? old received outdegree = some (canonicalize (rawUpdate old received outdegree)) := by
  simp only [updateVista?, valid, Bool.not_true, Bool.false_eq_true, if_false, receivedCheck,
    Option.pure_def, rawUpdate, mergeMessage_eq]
theorem updateVista_sound (old : Vista) (received : List (Vista × Nat)) (outdegree : Nat)
    (next : Vista) (success : updateVista? old received outdegree = some next) :
    (next.node next.bottom).level = (old.node old.bottom).level + 1 ∧
    decodeNode next ((old.node old.bottom).level + 1) next.bottom =
      (old.denotes, outdegree, receivedHistories (old.node old.bottom).level received) := by
  have valid : old.valid = true := by
    cases hv : old.valid with
    | false => simp [updateVista?, hv] at success
    | true => rfl
  have receivedCheck : received.all (fun message => message.2 > 0 && message.1.valid &&
      (message.1.node message.1.bottom).level == (old.node old.bottom).level) = true := by
    cases hr : received.all (fun message => message.2 > 0 && message.1.valid &&
        (message.1.node message.1.bottom).level == (old.node old.bottom).level) with
    | false => simp [updateVista?, valid, hr] at success
    | true => rfl
  have receivedValid : ∀ message ∈ received, message.1.valid = true ∧
      (message.1.node message.1.bottom).level = (old.node old.bottom).level := by
    intro message hm
    have h := List.all_eq_true.mp receivedCheck message hm
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.2, h.2⟩
  have identify : next = canonicalize (rawUpdate old received outdegree) := by
    simpa only [updateVista?, valid, Bool.not_true, Bool.false_eq_true, if_false,
      receivedCheck, Option.pure_def, Option.some.injEq, rawUpdate, mergeMessage_eq] using success.symm
  subst next
  let source := rawUpdate old received outdegree
  have correct := rawUpdate_correct old received outdegree valid receivedValid
  have inside := rawUpdate_bottom_lt old received outdegree
  have relabels := canonicalize_relabels_of_references source
    (references_lower_of_structure source correct.1 correct.2.1)
  constructor
  · have h := congrArg Node.level (relabels source.bottom inside)
    rw [canonicalize_eq_fold]
    have hh : ((Vista.mk (canonicalState source).1 ((canonicalState source).2[source.bottom]?.getD 0)).node
        ((canonicalState source).2[source.bottom]?.getD 0)).level = (source.node source.bottom).level := by
      simpa only [referenceMap, canonicalize_eq_fold] using h
    exact hh.trans correct.2.2.1
  · have h := canonicalize_decode_of_structure source correct.1 correct.2.1 source.bottom inside
    rw [correct.2.2.1] at h
    simpa only [canonicalize_eq_fold] using h.trans correct.2.2.2
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem countsSorted_of_sparse (bundles : List (Nat × Nat)) (sparse : Sparse bundles) :
    countsSorted bundles = true := by
  induction bundles with
  | nil => rfl
  | cons edge rest ih =>
      have tail := sparse_tail edge rest sparse
      simp only [countsSorted, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨sparse.2 edge (by simp), ?_⟩, ih tail⟩
      cases rest with
      | nil => rfl
      | cons next rest =>
          simpa only [List.head?_cons, Option.map_some, Option.getD_some, decide_eq_true_eq] using
            (List.pairwise_cons.mp sparse.1).1 next (by simp)
theorem sparse_addCount (index count : Nat) (bundles : List (Nat × Nat))
    (sparse : Sparse bundles) : Sparse (addCount index count bundles) := by
  induction bundles with
  | nil =>
      by_cases hc : count = 0
      · simp [addCount, hc, Sparse]
      · simp [addCount, hc, Sparse, Nat.pos_of_ne_zero hc]
  | cons edge rest ih =>
      rcases edge with ⟨i, c⟩
      have tail := sparse_tail (i, c) rest sparse
      have first := (List.pairwise_cons.mp sparse.1).1
      have positive := sparse.2 (i, c) (by simp)
      by_cases hc : count = 0
      · simpa only [addCount, beq_iff_eq, hc, if_true] using sparse
      by_cases hi : index = i
      · subst i
        simp only [addCount, beq_iff_eq, hc, if_false, if_true]
        exact ⟨List.pairwise_cons.mpr ⟨first, tail.1⟩,
          by intro e he; rcases List.mem_cons.mp he with rfl | he
             · omega
             · exact tail.2 e he⟩
      by_cases hlt : index < i
      · simp only [addCount, beq_iff_eq, hc, hi, hlt, if_false, if_true]
        refine ⟨List.pairwise_cons.mpr ⟨?_, sparse.1⟩, ?_⟩
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hlt
          · exact hlt.trans (first e he)
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact Nat.pos_of_ne_zero hc
          · exact sparse.2 e he
      · simp only [addCount, beq_iff_eq, hc, hi, hlt, if_false]
        have next := ih tail
        refine ⟨List.pairwise_cons.mpr ⟨?_, next.1⟩, ?_⟩
        · exact bundleKeys_addCount (fun key => i < key) index count rest (by omega) first
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact positive
          · exact next.2 e he
theorem sparse_reindex (mapping : Array Nat) (bundles accumulated : List (Nat × Nat))
    (sparse : Sparse accumulated) :
    Sparse (bundles.foldl
      (fun acc edge => addCount (mapping[edge.1]?.getD 0) edge.2 acc) accumulated) := by
  induction bundles generalizing accumulated with
  | nil => exact sparse
  | cons edge rest ih => exact ih _ (sparse_addCount _ _ _ sparse)
theorem referenceMap_countsSorted (mapping : Array Nat) (node : Node) :
    countsSorted (referenceMap mapping node).incoming = true :=
  countsSorted_of_sparse _ (sparse_reindex mapping node.incoming [] (by simp [Sparse]))
def NodeReady (vista : Vista) (node : Node) : Prop :=
  (node.level = 0 ∧ node.parent = none ∧ node.degree = 0 ∧ node.incoming = []) ∨
  (node.level ≠ 0 ∧ ∃ p, node.parent = some p ∧ p < vista.nodes.size ∧
    (vista.node p).level + 1 = node.level ∧ (vista.node p).leader = node.leader ∧
    countsSorted node.incoming = true ∧ ∀ edge ∈ node.incoming,
      edge.1 < vista.nodes.size ∧ (vista.node edge.1).level + 1 = node.level)
def NodesValid (vista : Vista) : Prop :=
  ∀ i, i < vista.nodes.size → nodeValid vista i = true
theorem nodesValid_of_valid (vista : Vista) (valid : vista.valid = true) : NodesValid vista :=
  nodeValid_of_valid vista valid
theorem nodeReady_of_check (vista : Vista) (i : Nat) (inside : i < vista.nodes.size)
    (valid : nodeValid vista i = true) : NodeReady vista (vista.node i) := by
  by_cases zero : (vista.node i).level = 0
  · exact Or.inl ⟨zero, nodeValid_zero vista i valid zero⟩
  · obtain ⟨p, hp, hpi, level, leader, counts, incoming⟩ := nodeValid_positive vista i valid zero
    exact Or.inr ⟨zero, p, hp, hpi.trans inside, level, leader, counts,
      fun e he => ⟨(incoming e he).1.trans inside, (incoming e he).2⟩⟩
theorem nodeValid_of_fields (vista : Vista) (i : Nat)
    (fields : (vista.node i).level = 0 ∧ (vista.node i).parent = none ∧
        (vista.node i).degree = 0 ∧ (vista.node i).incoming = [] ∨
      (vista.node i).level ≠ 0 ∧ ∃ p, (vista.node i).parent = some p ∧ p < i ∧
        (vista.node p).level + 1 = (vista.node i).level ∧
        (vista.node p).leader = (vista.node i).leader ∧
        countsSorted (vista.node i).incoming = true ∧ ∀ e ∈ (vista.node i).incoming,
          e.1 < i ∧ (vista.node e.1).level + 1 = (vista.node i).level) :
    nodeValid vista i = true := by
  rcases fields with ⟨zero, parent, degree, incoming⟩ | ⟨positive, p, parent, bound, level, leader, counts, incoming⟩
  · simp [nodeValid, zero, parent, degree, incoming]
  · simp only [nodeValid, beq_iff_eq, positive, if_false, parent, Bool.and_eq_true,
      decide_eq_true_eq, counts, and_true]
    exact ⟨⟨⟨bound, level⟩, leader⟩,
      List.all_eq_true.mpr (by intro e he; simpa using incoming e he)⟩
theorem nodeValid_of_extends (source target : Vista) (extension : Extends source target)
    (i : Nat) (inside : i < source.nodes.size) (valid : nodeValid source i = true) :
    nodeValid target i = true := by
  apply nodeValid_of_fields
  rw [extension i inside]
  by_cases zero : (source.node i).level = 0
  · exact Or.inl ⟨zero, nodeValid_zero source i valid zero⟩
  · obtain ⟨p, hp, hpi, level, leader, counts, incoming⟩ := nodeValid_positive source i valid zero
    refine Or.inr ⟨zero, p, hp, hpi, ?_, ?_, counts, ?_⟩
    · simpa only [extension p (hpi.trans inside)] using level
    · simpa only [extension p (hpi.trans inside)] using leader
    · intro e he
      obtain ⟨hei, hel⟩ := incoming e he
      exact ⟨hei, by simpa only [extension e.1 (hei.trans inside)] using hel⟩
theorem nodesValid_push (vista : Vista) (node : Node)
    (valid : NodesValid vista) (ready : NodeReady vista node) :
    NodesValid ⟨vista.nodes.push node, vista.bottom⟩ := by
  intro i hi
  have le : i ≤ vista.nodes.size := Nat.le_of_lt_succ (by simpa only [Array.size_push] using hi)
  rcases lt_or_eq_of_le le with inside | rfl
  · exact nodeValid_of_extends vista _ (fun j hj => node_push_old _ _ _ _ hj) i inside (valid i inside)
  · apply nodeValid_of_fields
    rw [node_push_last]
    rcases ready with zero | ⟨positive, p, hp, bound, level, leader, counts, incoming⟩
    · exact Or.inl zero
    · exact Or.inr ⟨positive, p, hp, bound,
        by simpa only [node_push_old _ _ _ _ bound] using level,
        by simpa only [node_push_old _ _ _ _ bound] using leader,
        counts, fun e he => ⟨(incoming e he).1,
          by simpa only [node_push_old _ _ _ _ (incoming e he).1] using (incoming e he).2⟩⟩
theorem intern_nodesValid (nodes : Array Node) (node : Node)
    (valid : NodesValid ⟨nodes, 0⟩) (ready : NodeReady ⟨nodes, 0⟩ node) :
    NodesValid ⟨(intern nodes node).1, 0⟩ := by
  unfold intern
  split
  · exact valid
  · exact nodesValid_push ⟨nodes, 0⟩ node valid ready
theorem referenceMap_nodeReady (source target : Vista) (mapping : Array Nat) (node : Node)
    (ready : NodeReady source node) (relabels : Relabels source target mapping)
    (bounded : ∀ i, i < source.nodes.size → mapping[i]?.getD 0 < target.nodes.size) :
    NodeReady target (referenceMap mapping node) := by
  have fields (i : Nat) (hi : i < source.nodes.size) :
      (target.node (mapping[i]?.getD 0)).level = (source.node i).level ∧
      (target.node (mapping[i]?.getD 0)).leader = (source.node i).leader := by
    rw [relabels i hi]
    exact ⟨rfl, rfl⟩
  rcases ready with ⟨zero, parent, degree, incoming⟩ | ⟨positive, p, hp, bound, level, leader, _, incoming⟩
  · left
    simp only [referenceMap, zero, parent, degree, incoming, Option.map_none, List.foldl_nil, and_self]
  · right
    refine ⟨positive, mapping[p]?.getD 0, by simp only [referenceMap, hp, Option.map_some],
      bounded p bound, ?_, ?_, referenceMap_countsSorted mapping node, ?_⟩
    · exact (congrArg (· + 1) (fields p bound).1).trans level
    · exact (fields p bound).2.trans leader
    · apply referenceMap_keys (fun i => i < target.nodes.size ∧ (target.node i).level + 1 = node.level)
      intro e he
      exact ⟨bounded e.1 (incoming e he).1,
        (congrArg (· + 1) (fields e.1 (incoming e he).1).1).trans (incoming e he).2⟩
theorem intern_nodup (nodes : Array Node) (node : Node) (distinct : nodes.toList.Nodup) :
    (intern nodes node).1.toList.Nodup := by
  unfold intern
  split
  · exact distinct
  · rename_i absent
    rw [Array.toList_push, List.nodup_append]
    refine ⟨distinct, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst y
    intro equal
    subst x
    obtain ⟨i, hi, equal⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hx)
    have no := List.find?_eq_none.mp absent i (List.mem_range.mpr hi)
    simp only [Array.getElem?_eq_getElem hi, Option.getD_some, equal, beq_self_eq_true] at no
    contradiction
theorem nodesValid_topological (vista : Vista) (valid : NodesValid vista) : Topological vista := by
  intro i hi
  by_cases zero : (vista.node i).level = 0
  · obtain ⟨parent, _, incoming⟩ := nodeValid_zero vista i (valid i hi) zero
    exact ⟨by intro p hp; rw [parent] at hp; contradiction,
      by intro e he; rw [incoming] at he; contradiction⟩
  · obtain ⟨p, hp, bound, _, _, _, incoming⟩ := nodeValid_positive vista i (valid i hi) zero
    exact ⟨by intro q hq; have eq := Option.some.inj (hp.symm.trans hq); simpa only [← eq] using bound,
      fun e he => (incoming e he).1⟩
theorem nodesValid_references (vista : Vista) (valid : NodesValid vista)
    (i : Nat) (hi : i < vista.nodes.size) :
    ReferencesIn (vista.node i) (lowerNodes vista (vista.node i).level) := by
  by_cases zero : (vista.node i).level = 0
  · obtain ⟨parent, _, incoming⟩ := nodeValid_zero vista i (valid i hi) zero
    exact ⟨by intro p hp; rw [parent] at hp; contradiction,
      by intro e he; rw [incoming] at he; contradiction⟩
  · obtain ⟨p, hp, bound, level, _, _, incoming⟩ := nodeValid_positive vista i (valid i hi) zero
    constructor
    · intro q hq
      have eq := Option.some.inj (hp.symm.trans hq)
      subst q
      exact (mem_lowerNodes _ _ _).mpr ⟨bound.trans hi, by omega⟩
    · intro e he
      obtain ⟨bound, level⟩ := incoming e he
      exact (mem_lowerNodes _ _ _).mpr ⟨bound.trans hi, by omega⟩
theorem nodesValid_of_push (nodes : Array Node) (node : Node) (bottom : Nat)
    (valid : NodesValid ⟨nodes.push node, bottom⟩) :
    NodesValid ⟨nodes, bottom⟩ ∧ NodeReady ⟨nodes, bottom⟩ node := by
  have check (i : Nat) (inside : i < nodes.size) : nodeValid ⟨nodes, bottom⟩ i = true := by
    have hi : i < (nodes.push node).size := by simp only [Array.size_push]; omega
    have current := valid i hi
    by_cases zero : ((Vista.mk (nodes.push node) bottom).node i).level = 0
    · have fields := nodeValid_zero _ i current zero
      apply nodeValid_of_fields
      left
      simpa only [node_push_old _ _ _ _ inside] using And.intro zero fields
    · obtain ⟨p, hp, bound, level, leader, counts, incoming⟩ := nodeValid_positive _ i current zero
      apply nodeValid_of_fields
      rw [node_push_old _ _ _ _ inside] at zero hp level leader counts incoming
      right
      exact ⟨zero, p, hp, bound,
        by simpa only [node_push_old _ _ _ _ (bound.trans inside)] using level,
        by simpa only [node_push_old _ _ _ _ (bound.trans inside)] using leader,
        counts, fun e he => ⟨(incoming e he).1,
          by simpa only [node_push_old _ _ _ _ ((incoming e he).1.trans inside)] using (incoming e he).2⟩⟩
  refine ⟨check, ?_⟩
  have current := valid nodes.size (by simp)
  by_cases zero : node.level = 0
  · have fields := nodeValid_zero _ nodes.size current (by simpa only [node_push_last] using zero)
    exact Or.inl ⟨zero, by simpa only [node_push_last] using fields⟩
  · obtain ⟨p, hp, bound, level, leader, counts, incoming⟩ :=
      nodeValid_positive _ nodes.size current (by simpa only [node_push_last] using zero)
    simp only [node_push_last] at hp level leader counts incoming
    exact Or.inr ⟨zero, p, hp, bound,
      by simpa only [node_push_old _ _ _ _ bound] using level,
      by simpa only [node_push_old _ _ _ _ bound] using leader,
      counts, fun e he => ⟨(incoming e he).1,
        by simpa only [node_push_old _ _ _ _ (incoming e he).1] using (incoming e he).2⟩⟩
theorem importVista_nodesValid (pool : Array Node) (source : Vista)
    (poolValid : NodesValid ⟨pool, 0⟩) (sourceValid : NodesValid source) :
    NodesValid ⟨(importVista pool source).1, 0⟩ := by
  rcases source with ⟨⟨nodes⟩, bottom⟩
  induction nodes using List.reverseRecOn with
  | nil => exact poolValid
  | append_singleton nodes node ih =>
      let previous : Vista := ⟨⟨nodes⟩, bottom⟩
      have pushed : (⟨nodes ++ [node]⟩ : Array Node) = previous.nodes.push node := by
        apply Array.ext'
        simp [previous]
      rw [pushed] at sourceValid ⊢
      obtain ⟨oldValid, ready⟩ := nodesValid_of_push _ _ _ sourceValid
      have beforeCorrect := importVista_correct pool previous (nodesValid_topological _ oldValid)
      rw [importVista_push]
      exact intern_nodesValid _ _ (ih oldValid)
        (referenceMap_nodeReady previous _ _ node ready beforeCorrect.2.2.2 beforeCorrect.2.2.1)
theorem importVista_nodup (pool : Array Node) (source : Vista) (distinct : pool.toList.Nodup) :
    (importVista pool source).1.toList.Nodup := by
  have fold (nodes : List Node) (state : Array Node × Array Nat) (h : state.1.toList.Nodup) :
      (nodes.foldl (fun state node =>
        let next := intern state.1 (referenceMap state.2 node)
        (next.1, state.2.push next.2)) state).1.toList.Nodup := by
    induction nodes generalizing state with
    | nil => exact h
    | cons node rest ih => exact ih _ (intern_nodup _ _ h)
  unfold importVista
  rw [← Array.foldl_toList]
  exact fold source.nodes.toList (pool, #[]) distinct
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
 def incomingCheck (bound : Nat) (previous : Option Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (index,count)::rest => decide (0<count) && decide (index<bound) &&
      previous.all (fun p=>decide (p< index)) && incomingCheck bound (some index) rest
theorem incomingCheck_cons (bound index count : Nat) (previous : Option Nat) (rest : List (Nat × Nat)) :
    incomingCheck bound previous ((index,count)::rest)=true ↔
      0<count ∧ index<bound ∧ (∀ p∈previous,p< index) ∧ incomingCheck bound (some index) rest=true := by
  simp only [incomingCheck,Bool.and_eq_true,decide_eq_true_eq,Option.all_eq_true]
  tauto
theorem incomingCheck_previous (bound : Nat) (previous : Option Nat) (edges : List (Nat × Nat)) :
    incomingCheck bound previous edges=true ↔
      incomingCheck bound none edges=true ∧ ∀ edge∈edges.head?,∀ p∈previous,p<edge.1 := by
  cases edges with
  | nil => simp [incomingCheck]
  | cons edge rest => rcases edge with ⟨i,c⟩; simp only [incomingCheck_cons,List.head?_cons,Option.mem_some_iff]; simp; tauto
theorem incomingCheck_iff (bound : Nat) (edges : List (Nat × Nat)) :
    incomingCheck bound none edges=true ↔ Executable.countsSorted edges=true ∧
      edges.all (fun edge=>decide (edge.1<bound))=true := by
  induction edges with
  | nil => simp [incomingCheck,Executable.countsSorted]
  | cons edge rest ih =>
      rcases edge with ⟨i,c⟩
      rw [incomingCheck_cons,incomingCheck_previous,ih]
      simp only [Option.not_mem_none,Executable.countsSorted,Bool.and_eq_true,
        decide_eq_true_eq,List.all_cons,Option.mem_some_iff]
      cases rest with
      | nil => simp; tauto
      | cons edge rest => simp; tauto
def incomingPayloadCheck (bound previous : List Bool) (first : Bool) (parsed : PairParseResult) : Bool :=
  parsed.accepted && canonicalPayload parsed.first && lastPayloadBit false parsed.second &&
    !Binary.compareBits true bound parsed.first &&
    (first || !Binary.compareBits true parsed.first previous)
theorem positivePayload_iff (bits : List Bool) :
    lastPayloadBit false bits=true ↔ canonicalPayload bits=true ∧ 0<Encoding.value bits := by
  cases bits with
  | nil => simp [lastPayloadBit,canonicalPayload,Encoding.value]
  | cons bit bits =>
      have canon : lastPayloadBit false (bit::bits)=canonicalPayload (bit::bits) := rfl
      rw [canon]
      constructor
      · intro h
        refine ⟨h,?_⟩
        have canonical := (canonicalPayload_iff _).mp h
        by_contra zero
        have z : Encoding.value (bit::bits)=0 := by omega
        rw [z] at canonical
        simp at canonical
      · exact And.left
theorem incomingPayloadCheck_iff (bound previous : List Bool) (first : Bool) (parsed : PairParseResult) :
    incomingPayloadCheck bound previous first parsed=true ↔
      parsed.accepted=true ∧ parsed.first=(Encoding.value parsed.first).bits ∧
      parsed.second=(Encoding.value parsed.second).bits ∧ 0<Encoding.value parsed.second ∧
      Encoding.value parsed.first<Encoding.value bound ∧
      (first=true ∨ Encoding.value previous<Encoding.value parsed.first) := by
  have neg (a b : List Bool) : (!Binary.compareBits true a b)=true ↔ Encoding.value b<Encoding.value a := by
    have comparison:=Binary.compareBits_le a b
    cases h : Binary.compareBits true a b <;> simp_all
  simp only [incomingPayloadCheck,Bool.and_eq_true,Bool.or_eq_true,positivePayload_iff,
    canonicalPayload_iff,neg]
  tauto
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def positiveRoles : Fin 4 ↪ Fin 11:=⟨![0,6,7,9],by decide⟩
def rangeRoles : Fin 6 ↪ Fin 11:=⟨![0,1,6,7,8,9],by decide⟩
def levelRoles : Fin 7 ↪ Fin 11:=⟨![2,3,6,7,8,9,10],by decide⟩
def leaderRoles : Fin 6 ↪ Fin 11:=⟨![4,5,6,7,8,9],by decide⟩
def parentFieldsRoutine : Routine 9:=
  sequence (positivePreserving 7 positiveRoles)
    (sequence (leGuard 5 rangeRoles)
      (sequence (successorGuard 4 levelRoles) (equalityGuard 5 leaderRoles)))
def parentFieldsCheck (store : Store 9) : Bool:=
  ((lastPayloadBit false (store 0) && Binary.compareBits true (store 0) (store 1)) &&
    decide (Machine.increment (store 2)=store 3)) && decide (store 4=store 5)
def parentFieldsCost (store : Store 9) : Nat:=
  (6*(store 0).length+12)+1+((Binary.preservingCompareCost (store 0) (store 1)+4)+1+
    (successorCost (store 2) (store 3)+1+(Compare.preservingCost (store 4) (store 5)+4)))
theorem parentFields_executes (store : Store 9) (accepted : Bool) (tail : List Bool)
    (flag : store 6=accepted::tail) (empty : ∀ r : Fin 11,7≤r.val → store r=[]) :
    Executes parentFieldsRoutine store (parentFieldsCost store)
      (Function.update store 6 ((accepted && parentFieldsCheck store)::tail)) := by
  let p:=lastPayloadBit false (store 0)
  let b:=Binary.compareBits true (store 0) (store 1)
  let l:=decide (Machine.increment (store 2)=store 3)
  have positive:=positivePreserving_executes 7 positiveRoles store accepted tail flag
    (empty 7 (by decide)) (empty 9 (by decide))
  change Executes (positivePreserving 7 positiveRoles) store (6*(store 0).length+12)
    (Function.update store 6 ((accepted && p)::tail)) at positive
  let posStore:=Function.update store 6 ((accepted && p)::tail)
  have ranged:=leGuard_executes 5 rangeRoles posStore (accepted && p) tail
    (by simp [posStore,rangeRoles])
    (by simp [posStore,rangeRoles,empty 7 (by decide)])
    (by simp [posStore,rangeRoles,empty 8 (by decide)])
    (by simp [posStore,rangeRoles,empty 9 (by decide)])
  change Executes (leGuard 5 rangeRoles) posStore
    (Binary.preservingCompareCost (posStore 0) (posStore 1)+4)
    (Function.update posStore 6 (((accepted && p) &&
      Binary.compareBits true (posStore 0) (posStore 1))::tail)) at ranged
  simp [posStore] at ranged
  let rangeStore:=Function.update store 6 (((accepted && p) && b)::tail)
  have leveled:=successorGuard_executes 4 levelRoles rangeStore ((accepted && p) && b) tail
    (by simp [rangeStore,levelRoles]) (by
      intro i member
      fin_cases i <;> simp only [Finset.mem_insert,Finset.mem_singleton] at member
      all_goals first | contradiction | simp [rangeStore,levelRoles,empty])
  change Executes (successorGuard 4 levelRoles) rangeStore (successorCost (rangeStore 2) (rangeStore 3))
    (Function.update rangeStore 6 ((((accepted && p) && b) &&
      decide (Machine.increment (rangeStore 2)=rangeStore 3))::tail)) at leveled
  simp [rangeStore] at leveled
  let levelStore:=Function.update store 6 (((((accepted && p) && b) && l))::tail)
  have leaders:=equalityGuard_executes 5 leaderRoles levelStore ((((accepted && p) && b) && l)) tail
    (by simp [levelStore,leaderRoles])
    (by simp [levelStore,leaderRoles,empty 7 (by decide)])
    (by simp [levelStore,leaderRoles,empty 8 (by decide)])
    (by simp [levelStore,leaderRoles,empty 9 (by decide)])
  change Executes (equalityGuard 5 leaderRoles) levelStore
    (Compare.preservingCost (levelStore 4) (levelStore 5)+4)
    (Function.update levelStore 6 ((((((accepted && p) && b) && l)) &&
      decide (levelStore 4=levelStore 5))::tail)) at leaders
  simp [levelStore] at leaders
  have composed:=positive.sequence (ranged.sequence (leveled.sequence leaders))
  simpa [parentFieldsRoutine,parentFieldsCost,parentFieldsCheck,p,b,l,Bool.and_assoc] using composed
theorem parentFieldsCost_le (store : Store 9) :
    parentFieldsCost store≤100*((store 0).length+(store 1).length+(store 2).length+
      (store 3).length+(store 4).length+(store 5).length+1) := by
  have range:=Binary.preservingCompareCost_le (store 0) (store 1)
  have level:=successorCost_le (store 2) (store 3)
  have leader:=Compare.preservingCost_le (store 4) (store 5)
  unfold parentFieldsCost
  omega
def parentInput (index : Nat) (node parent : Executable.Node) : Store 9:=
  ![(parentCode node).bits,index.bits,parent.level.bits,node.level.bits,[parent.leader],[node.leader],[],[],[],[],[]]
def parentCondition (index : Nat) (node parent : Executable.Node) : Bool:=
  0<parentCode node && parentCode node ≤ index && parent.level+1==node.level && parent.leader==node.leader
theorem parentFieldsCheck_typed (index : Nat) (node parent : Executable.Node) :
    parentFieldsCheck (parentInput index node parent)=parentCondition index node parent := by
  have positive : lastPayloadBit false (parentCode node).bits=decide (0<parentCode node) := by
    apply Bool.eq_iff_iff.mpr
    rw [positivePayload_iff]
    simp only [Encoding.value_bits,decide_eq_true_eq]
    have canonical : canonicalPayload (parentCode node).bits=true :=
      (canonicalPayload_iff _).mpr (by rw [Encoding.value_bits])
    simp [canonical]
  have compared:=Binary.compareBits_le (parentCode node).bits index.bits
  simp only [Encoding.value_bits] at compared
  have comparison : Binary.compareBits true (parentCode node).bits index.bits=
      decide (parentCode node ≤ index) := by exact Bool.eq_iff_iff.mpr (by simpa using compared)
  change (((lastPayloadBit false (parentCode node).bits && Binary.compareBits true (parentCode node).bits index.bits) &&
    decide (Machine.increment parent.level.bits=node.level.bits)) && decide ([parent.leader]=[node.leader])) = parentCondition index node parent
  rw [positive,comparison,successor_naturals]
  apply Bool.eq_iff_iff.mpr
  simp [parentCondition]
theorem nodeValid_parent_eq (vista : Executable.Vista) (index parent : Nat)
    (positive : (vista.node index).level≠0) (reference : (vista.node index).parent=some parent) :
    Executable.nodeValid vista index =
      (parentCondition index (vista.node index) (vista.node parent) &&
      Executable.countsSorted (vista.node index).incoming &&
      (vista.node index).incoming.all (fun edge => edge.1 < index &&
        (vista.node edge.1).level+1 == (vista.node index).level)) := by
  simp [Executable.nodeValid,parentCondition,parentCode,reference,positive]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def lookupReadRoles : Fin 20 ↪ Fin 28 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b eq;apply Fin.ext;exact congrArg (fun r:Fin 28=>r.val) eq
def lookupFieldRoles : Fin 11 ↪ Fin 28:=⟨![22,24,0,21,3,23,1,4,5,6,7],by decide⟩
def parentLookup : Routine 26:=
  sequence (mapRegisters lookupReadRoles selectedHeader)
    (mapRegisters lookupFieldRoles parentFieldsRoutine)
def lookupStore (store : Store 26) (parent : Executable.Node) : Store 26:=
  fun r=>if r=19 then nodeSuffix parent else if r=0 then parent.level.bits
    else if r=2 then (parentCode parent).bits else if r=3 then [parent.leader] else store r
theorem lookupRead_get (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (output : store 19=[]) (values : List Executable.Node) (parent : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (index : (store 18).length=parent.val) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode values[parent]).length+36,
      Executes (mapRegisters lookupReadRoles selectedHeader) store time (lookupStore store values[parent]) := by
  let localStore : Store 18:=store ∘ lookupReadRoles
  have localWork (r : Fin 17) (ne : r≠1) : localStore (DagParser.nodeRoles r)=[] := by
    apply work
    · exact r.isLt
    · intro eq
      apply ne
      apply Fin.ext
      exact congrArg (fun x:Fin 28=>x.val) eq
  obtain ⟨time,bounded,executed⟩:=selectedHeader_get localStore accepted tail status localWork output
    values parent suffix source index
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame selectedHeader lookupReadRoles store (lookupStore store values[parent])
    localStore (selectedHeaderStore localStore values[parent]) time rfl _ _ executed
  · intro r
    fin_cases r <;> simp [lookupStore,selectedHeaderStore,lookupReadRoles,localStore,Function.comp_apply]
  · intro r outside
    have n0 : r≠0:=by intro eq;subst r;exact outside 0 rfl
    have n2 : r≠2:=by intro eq;subst r;exact outside 2 rfl
    have n3 : r≠3:=by intro eq;subst r;exact outside 3 rfl
    have n19 : r≠19:=by intro eq;subst r;exact outside 19 rfl
    simp [lookupStore,n0,n2,n3,n19]
theorem parentLookup_get (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (output : store 19=[]) (values : List Executable.Node) (parent : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (index : (store 18).length=parent.val) (current : Nat) (node : Executable.Node)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentIndex : store 24=current.bits) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode values[parent]).length+37+
        100*((parentCode node).size+current.size+values[parent].level.size+node.level.size+3),
      Executes parentLookup store time
        (Function.update (lookupStore store values[parent]) 1
          ((accepted && parentCondition current node values[parent])::tail)) := by
  obtain ⟨readTime,readBound,readRun⟩:=lookupRead_get store accepted tail status work output
    values parent suffix source index
  let parsed:=lookupStore store values[parent]
  let localStore : Store 9:=parsed ∘ lookupFieldRoles
  have localStatus : localStore 6=accepted::tail:=by simp [localStore,parsed,lookupStore,lookupFieldRoles,status]
  have localWork (r : Fin 11) (inside : 7≤r.val) : localStore r=[] := by
    fin_cases r <;> norm_num at inside
    all_goals simp [localStore,parsed,lookupStore,lookupFieldRoles,work]
  have check : parentFieldsCheck localStore=parentCondition current node values[parent] := by
    have h:=parentFieldsCheck_typed current node values[parent]
    simpa [parentFieldsCheck,parentInput,localStore,parsed,lookupStore,lookupFieldRoles,reference,
      currentIndex,level,leader] using h
  have fields:=parentFields_executes localStore accepted tail localStatus localWork
  rw [check] at fields
  let target:=Function.update parsed 1 ((accepted && parentCondition current node values[parent])::tail)
  have relocated : Executes (mapRegisters lookupFieldRoles parentFieldsRoutine) parsed
      (parentFieldsCost localStore) target := by
    apply relocate_executes_frame parentFieldsRoutine lookupFieldRoles parsed target localStore
      (Function.update localStore 6 ((accepted && parentCondition current node values[parent])::tail))
      (parentFieldsCost localStore) rfl _ _ fields
    · intro r
      fin_cases r <;> simp [target,localStore,lookupFieldRoles]
    · intro r outside
      have ne : r≠1:=by intro eq;subst r;exact outside 6 rfl
      simp [target,ne]
  have fieldBound : parentFieldsCost localStore ≤
      100*((parentCode node).size+current.size+values[parent].level.size+node.level.size+3) := by
    simpa [localStore,lookupFieldRoles,parsed,lookupStore,reference,currentIndex,level,leader,Encoding.bits_length]
      using parentFieldsCost_le localStore
  refine ⟨readTime+1+parentFieldsCost localStore,?_,readRun.sequence relocated⟩
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def binaryParentCheck : Routine 26:=sequence prepareParent parentLookup
def parentCheck (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Bool:=
  match node.parent with
  | none=>false
  | some p=>p < current && (values[p]?.getD default).level+1==node.level &&
      (values[p]?.getD default).leader==node.leader
def selectedParent (values : List Executable.Node) (current : Nat) (node : Executable.Node)
    (inside : current<values.length) : Fin values.length:=
  ⟨min (parentCode node) current-1,by omega⟩
theorem selectedParent_condition (values : List Executable.Node) (current : Nat)
    (node : Executable.Node) (inside : current<values.length) :
    (decide (parentCode node≤current) &&
      parentCondition current node values[selectedParent values current node inside])=
      parentCheck values current node := by
  cases reference : node.parent with
  | none=>simp [parentCheck,parentCondition,parentCode,reference]
  | some p=>
    by_cases before : p<current
    · have fits : p+1≤current:=by omega
      have bounded : p<values.length:=by omega
      have selected : selectedParent values current node inside=⟨p,bounded⟩:=by
        apply Fin.ext
        simp [selectedParent,parentCode,reference,Nat.min_eq_left fits]
      simp [selected,parentCheck,parentCondition,parentCode,reference,fits,before,bounded]
    · have bad : ¬p+1≤current:=by omega
      simp [parentCheck,parentCondition,parentCode,reference,bad,before]
def binaryParentStore (store : Store 26) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Nat) (node : Executable.Node)
    (inside : current<values.length) : Store 26:=
  Function.update (lookupStore (prepareParentStore store accepted tail (parentCode node))
    values[selectedParent values current node inside]) 1 ((accepted && parentCheck values current node)::tail)
theorem binaryParentCheck_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentIndex : store 24=current.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 100*(current+2*(parentCode node).size+2)^3+
      (2*current+3)*2029*((store 17).length+1)^3+6*(store 17).length+7*current+
      6*(Encoding.node.encode values[selectedParent values current node inside]).length+38+
      100*((parentCode node).size+current.size+
        values[selectedParent values current node inside].level.size+node.level.size+3),
      Executes binaryParentCheck store time (binaryParentStore store accepted tail values current node inside) := by
  have preparedWork (r : Fin 28) (member : r∈({0,2,3,4,5,6,7,18,20,26}:Finset (Fin 28))) : store r=[] := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact work _ (by decide) (by decide) | exact extraWork _ (by decide)
  obtain ⟨prepareTime,prepareBound,preparedRun⟩:=prepareParent_executes store accepted tail status
    (parentCode node) reference preparedWork
  rw [budget] at prepareBound
  let prepared:=prepareParentStore store accepted tail (parentCode node)
  let selected:=selectedParent values current node inside
  let ok:=decide (parentCode node≤current)
  have preparedStatus : prepared 1=(accepted && ok)::tail:=by simp [prepared,prepareParentStore,budget,ok]
  have preparedEmpty (r : Fin 28) (small : r.val<17) (ne : r≠1) : prepared r=[] := by
    have ne18 : r≠18:=by intro eq;subst r;norm_num at small
    have ne25 : r≠25:=by intro eq;subst r;norm_num at small
    simp [prepared,prepareParentStore,ne,ne18,ne25,work r small ne]
  have preparedOutput : prepared 19=[]:=by simp [prepared,prepareParentStore,extraWork 19 (by decide)]
  have preparedSource : prepared 17=Encoding.sequence Encoding.node values++suffix:=by
    simp [prepared,prepareParentStore,source]
  have preparedIndex : (prepared 18).length=selected.val:=by
    simp [prepared,prepareParentStore,selected,selectedParent,budget]
  obtain ⟨lookupTime,lookupBound,lookupRun⟩:=parentLookup_get prepared (accepted && ok) tail preparedStatus
    preparedEmpty preparedOutput values selected suffix preparedSource preparedIndex current node
    (by simp [prepared,prepareParentStore,level]) (by simp [prepared,prepareParentStore,reference])
    (by simp [prepared,prepareParentStore,leader]) (by simp [prepared,prepareParentStore,currentIndex])
  have acceptance : ((accepted && ok) && parentCondition current node values[selected])=
      (accepted && parentCheck values current node) := by
    rw [Bool.and_assoc]
    exact congrArg (accepted && ·) (selectedParent_condition values current node inside)
  rw [acceptance] at lookupRun
  have lengthBound : (prepared 18).length≤current:=by rw [preparedIndex];dsimp [selected,selectedParent];omega
  have sourceSame : prepared 17=store 17:=by simp [prepared,prepareParentStore]
  rw [sourceSame] at lookupBound
  refine ⟨prepareTime+1+lookupTime,?_,preparedRun.sequence lookupRun⟩
  have mon : (2*(prepared 18).length+3)*2029*((store 17).length+1)^3≤
      (2*current+3)*2029*((store 17).length+1)^3 := by gcongr
  dsimp only [selected] at lookupBound
  omega
theorem parentCheck_vista (vista : Executable.Vista) (current : Nat) :
    parentCheck vista.nodes.toList current (vista.node current)=
      match (vista.node current).parent with
      | none=>false
      | some p=>p<current && (vista.node p).level+1==(vista.node current).level &&
          (vista.node p).leader==(vista.node current).leader := by
  simp [parentCheck,Executable.Vista.node]
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option maxRecDepth 4096
theorem node_metadata_size_le (node : Executable.Node) :
    (parentCode node).size+node.level.size ≤ (Encoding.node.encode node).length := by
  rw [Encoding.node_length]
  unfold Encoding.nodeBits parentCode
  omega
theorem node_sequence_count_le (values : List Executable.Node) :
    values.length ≤ (Encoding.sequence Encoding.node values).length := by
  induction values with
  | nil=>rfl
  | cons node values ih=>
    have positive : 0<(Encoding.node.encode node).length:=by
      rw [Encoding.node_length]
      unfold Encoding.nodeBits
      omega
    simp only [List.length_cons,Encoding.sequence,List.length_append]
    omega
theorem node_sequence_member_le (values : List Executable.Node) (node : Executable.Node)
    (member : node∈values) :
    (Encoding.node.encode node).length≤(Encoding.sequence Encoding.node values).length := by
  induction values with
  | nil=>simp at member
  | cons first values ih=>
    rcases List.mem_cons.mp member with rfl|inside
    · simp [Encoding.sequence]
    · have tail:=ih inside
      simp only [Encoding.sequence,List.length_append]
      omega
private theorem parent_cost_polynomial (L E i c s d e : Nat)
    (index : i≤L) (indexBits : s ≤ i) (parentLevel : d≤L) (nodeFields : c+e≤E) :
    100*(i+2*c+2)^3+(2*i+3)*2029*(L+1)^3+19*L+38+100*(c+s+d+e+3)≤
      10000*(L+E+1)^4 := by
  let S:=L+E+1
  have first : i+2*c+2≤2*S:=by dsimp [S];omega
  have factor : 2*i+3≤3*S:=by dsimp [S];omega
  have base : L+1≤S:=by dsimp [S];omega
  have preparation : 100*(i+2*c+2)^3≤800*S^3 := by
    calc
      _ ≤ 100*(2*S)^3:=by gcongr
      _ = _:=by ring
  have scanning : (2*i+3)*2029*(L+1)^3≤6087*S^4 := by
    calc
      _ ≤ (3*S)*2029*S^3:=by gcongr
      _ = _:=by ring
  have fields : 100*(c+s+d+e+3)≤300*S:=by dsimp [S];omega
  have linear : 19*L+38≤57*S:=by dsimp [S];omega
  have positive : 1≤S:=by dsimp [S];omega
  have cube : S^3≤S^4:=by exact Nat.pow_le_pow_right positive (by decide)
  have single : S≤S^4:=Nat.le_self_pow (by decide) _
  dsimp only [S] at preparation scanning fields linear cube single
  omega
theorem binaryParentCheck_polynomial (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentIndex : store 24=current.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 10000*((store 17).length+(Encoding.node.encode node).length+1)^4,
      Executes binaryParentCheck store time (binaryParentStore store accepted tail values current node inside) := by
  obtain ⟨time,bounded,executed⟩:=binaryParentCheck_executes store accepted tail status work extraWork
    values current node inside suffix source level reference leader currentIndex budget
  have count:=node_sequence_count_le values
  have indexBound : current≤(store 17).length:=by rw [source,List.length_append];omega
  have indexSize : current.size≤current:=Nat.size_le.mpr Nat.lt_two_pow_self
  let selected:=selectedParent values current node inside
  have selectedLength : (Encoding.node.encode values[selected]).length≤(store 17).length := by
    have member:=node_sequence_member_le values values[selected] (List.getElem_mem selected.isLt)
    rw [source,List.length_append]
    omega
  have selectedLevel : values[selected].level.size≤(store 17).length:=by
    have fields:=node_metadata_size_le values[selected]
    omega
  have finalBound:=parent_cost_polynomial (store 17).length (Encoding.node.encode node).length current
    (parentCode node).size current.size values[selected].level.size node.level.size
    indexBound indexSize selectedLevel (node_metadata_size_le node)
  change time≤100*(current+2*(parentCode node).size+2)^3+
      (2*current+3)*2029*((store 17).length+1)^3+6*(store 17).length+7*current+
      6*(Encoding.node.encode values[selected]).length+38+
      100*((parentCode node).size+current.size+values[selected].level.size+node.level.size+3) at bounded
  exact ⟨time,by omega,executed⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def sourceLevelRoles : Fin 7 ↪ Fin 28:=⟨![0,21,1,4,5,6,7],by decide⟩
def sourceLevelLookup : Routine 26:=
  sequence (mapRegisters lookupReadRoles selectedHeader) (successorGuard 21 sourceLevelRoles)
theorem sourceLevelLookup_get (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (output : store 19=[]) (values : List Executable.Node) (sourceIndex : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (index : (store 18).length=sourceIndex.val) (targetLevel : Nat)
    (level : store 21=targetLevel.bits) :
    ∃ time ≤ (2*(store 18).length+3)*2029*((store 17).length+1)^3+
        6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode values[sourceIndex]).length+72+
        16*values[sourceIndex].level.size+6*targetLevel.size,
      Executes sourceLevelLookup store time
        (Function.update (lookupStore store values[sourceIndex]) 1
          ((accepted && decide (values[sourceIndex].level+1=targetLevel))::tail)) := by
  obtain ⟨readTime,readBound,readRun⟩:=lookupRead_get store accepted tail status work output
    values sourceIndex suffix source index
  let parsed:=lookupStore store values[sourceIndex]
  have checked:=successorGuard_executes 21 sourceLevelRoles parsed accepted tail
    (by simp [parsed,lookupStore,sourceLevelRoles,status]) (by
      intro i member
      fin_cases i <;> simp only [Finset.mem_insert,Finset.mem_singleton] at member
      all_goals first | contradiction | simp [parsed,lookupStore,sourceLevelRoles,work])
  have oldLevel : parsed (sourceLevelRoles 0)=values[sourceIndex].level.bits:=by
    simp [parsed,lookupStore,sourceLevelRoles]
  have newLevel : parsed (sourceLevelRoles 1)=targetLevel.bits:=by
    simp [parsed,lookupStore,sourceLevelRoles,level]
  rw [oldLevel,newLevel,successor_naturals] at checked
  have cost:=successorCost_le values[sourceIndex].level.bits targetLevel.bits
  rw [Encoding.bits_length,Encoding.bits_length] at cost
  exact ⟨_,by omega,readRun.sequence checked⟩
end Counting.StackMachine.DagValidation
end


