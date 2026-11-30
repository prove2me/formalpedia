-- Prove2me | Definitions.hex_8a.hex_e8.Def_ADDN_A09_053
-- name    : ADDN_A09_053
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:34:47.961134+00:00
-- url     : https://prove2.me/theorems/8ae8a55a-fd49-599c-b112-6cc1e3ff4a8d
-- title:
--   ADDN library part A09_053
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityRoundAll`, `Counting.StackRealizabilityDepthUnary`, `Counting.StackRealizabilityDepthCounter`, `Counting.StackRealizabilityTypedCheck`, `Counting.RealizabilityRoundInputBounds`, `Counting.StackRealizabilityTypedBounds`, `Counting.StackRealizabilityShapeGate`, `Counting.StackRealizabilityValidBody`, `Counting.StackRealizabilityValidationGate`, `Counting.StackRealizabilityTotal`, `Counting.StackRealizabilityMachine`, `Counting.StackRealizabilityMachineSpec`, `Counting.StackRealizabilityDecision`, `Counting.StackRealizabilityCallFile`, `Counting.StackRealizabilityExternalFields`, `Counting.StackRealizabilityVistaRead`, `Counting.StackNetworkCertificateRead`, `Counting.StackDagCanonicalInitializeRead`, `Counting.StackDagCanonicalInitializeCount`, `Counting.StackDagCanonicalInitializeMapping`, `Counting.StackDagCanonicalInitialize` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A08_015`, `Definitions.Def_ADDN_A03_054`, `Definitions.Def_ADDN_A05_055`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_3b.Def_ADDN_A08_015
import Definitions.hex_43.hex_a5.Def_ADDN_A03_054
import Definitions.hex_80.hex_c1.Def_ADDN_A05_055
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def allRoundsSize (vista : Executable.Vista) (weights : Array Nat) (N : Nat) : Nat :=
  massInputSize vista.nodes.toList weights.toList+N.size+vista.nodes.size+
    (vista.node vista.bottom).level+4
private theorem outerCost_bound (count size : Nat) (bounded : count ≤ size) (positive : 1 ≤ size) :
    count*(2000000000000000000000000*size^24+2)+1 ≤
      3000000000000000000000000*size^25 := by
  have grow := Nat.mul_le_mul_right (2000000000000000000000000*size^24+2) bounded
  have power : 1 ≤ size^24 := Nat.one_le_pow _ _ positive
  rw [show size^25=size^24*size by rw [pow_succ]]
  nlinarith
theorem roundScan_all (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (N : Nat) (accepted : Bool) (tail : List Bool) (auxiliary : Fin 2→List Bool) :
    ∃ time ≤ 3000000000000000000000000*(allRoundsSize vista weights N)^25,
      Executes roundScan
        (roundFile (roundInputData vista.nodes.toList weights.toList N 0 (accepted::tail)
          (roundOuterData (List.replicate (vista.node vista.bottom).level true) auxiliary))) time
        (roundFile (roundInputData vista.nodes.toList weights.toList N (vista.node vista.bottom).level
          ((accepted && checkedRounds vista weights N)::tail) (roundOuterData [] auxiliary))) := by
  obtain ⟨time,bound,run⟩ := roundScan_executes vista weights valid length N tail auxiliary
    (List.replicate (vista.node vista.bottom).level true) 0 accepted
  simp only [List.length_replicate,Nat.zero_add,checkedRounds_range'] at run
  refine ⟨time,?_,run⟩
  simp only [List.length_replicate,Nat.add_zero] at bound
  apply bound.trans
  exact outerCost_bound _ _ (by omega) (by omega)
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
def depthCountRoles : CountWorkspace 89 := ⟨![72,97,0,2,3,4,85,5,6,7,73],by decide⟩
def depthUnary : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 87 73 0))
  (sequence (boundedCount 89 depthCountRoles)
    (sequence (ofProgram (combineFlagsProgram 98 85)) (sequence (clear 72) (clear 87))))
def roundsReadyStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  roundFile (roundInputData vista.nodes.toList values order 0 status
    (roundOuterData (List.replicate (vista.node vista.bottom).level true)
      ![ell.bits,Encoding.vista.encode vista]))
theorem depthUnary_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 100*(vista.nodes.size+(Encoding.natural.encode (vista.node vista.bottom).level).length+1)^3,
      Executes depthUnary (depthFramedStore vista values ell order (accepted::tail)) time
        (roundsReadyStore vista values ell order (accepted::tail)) := by
  let depth := (vista.node vista.bottom).level
  let start := depthFramedStore vista values ell order (accepted::tail)
  have copying := copy_executes 97 (87:Fin 100) 73 0 (by decide) (by decide) (by decide)
    start (by simp [start,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore])
  have budgetAt : start 87=List.replicate vista.nodes.size true := by simp [start,depthFramedStore,inputCountStore]
  have emptyAt : start 73=[] := by simp [start,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [budgetAt,emptyAt,List.append_nil,List.length_replicate] at copying
  let copied := Function.update start 73 (List.replicate vista.nodes.size true)
  have header : copied (depthCountRoles 0)=Encoding.natural.encode depth := by simp [copied,start,depthFramedStore,depthCountRoles,depth]
  obtain ⟨time,bound,counting⟩ := boundedNatural_executes 89 depthCountRoles copied depth header
    (by simp [copied,start,depthCountRoles,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore])
    (by intro i member;fin_cases i <;> simp_all [copied,start,depthCountRoles,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore])
  have fits : depth ≤ vista.nodes.size := Nat.le_of_lt (RealizabilityVerifier.valid_depth_lt_size vista valid)
  let counted := Function.update (Function.update start 97 (List.replicate depth true)) 85 (true::accepted::tail)
  have countedEq : boundedNaturalResult 89 depthCountRoles copied depth=counted := by
    simp only [boundedNaturalResult]
    funext i
    by_cases a:i=97 <;> by_cases b:i=73 <;> by_cases c:i=85 <;>
      simp_all [depthCountRoles,copied,start,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore,
        counted]
  rw [countedEq] at counting
  have joining := combineFlags_executes 98 (85:Fin 100) counted accepted true tail (by simp [counted])
  let joined := Function.update start 97 (List.replicate depth true)
  have joinedEq : Function.update counted 85 ((accepted && true)::tail)=joined := by
    simp only [counted,Bool.and_true,Function.update_idem]
    have status : joined 85=accepted::tail := by
      simp [joined,start,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore]
    rw [←status]
    exact Function.update_eq_self _ _
  rw [joinedEq] at joining
  have c0 := clear_executes (72:Fin 100) joined
  have codeAt : joined 72=Encoding.natural.encode depth := by simp [joined,start,depthFramedStore,depth]
  rw [codeAt] at c0
  let cleared := Function.update joined 72 []
  have c1 := clear_executes (87:Fin 100) cleared
  have countAt : cleared 87=List.replicate vista.nodes.size true := by
    simp [cleared,joined,start,depthFramedStore,inputCountStore]
  rw [countAt,List.length_replicate] at c1
  have final : Function.update cleared 87 []=roundsReadyStore vista values ell order (accepted::tail) := by
    funext i
    fin_cases i <;> simp [cleared,joined,start,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore,
      roundsReadyStore,roundFile,roundInputData,roundOuterData,depth]
  rw [final] at c1
  change time ≤ 64*((copied (depthCountRoles 10)).length+(Encoding.natural.encode depth).length+1)^3 at bound
  have copiedBudget : (copied (depthCountRoles 10)).length = vista.nodes.size := by
    change (List.replicate vista.nodes.size true).length = vista.nodes.size
    exact List.length_replicate
  rw [copiedBudget] at bound
  let S := vista.nodes.size+(Encoding.natural.encode depth).length+1
  change time ≤ 64*S^3 at bound
  have linear : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have small : vista.nodes.size+(Encoding.natural.encode depth).length ≤ S := by dsimp only [S];omega
  exact ⟨_,by change 5*vista.nodes.size+2+1+(time+1+(3+1+((Encoding.natural.encode depth).length+1+1+(vista.nodes.size+1)))) ≤ 100*S^3;omega,
    copying.sequence (counting.sequence (joining.sequence (c0.sequence c1)))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def depthCounter : Routine 98 := sequence depthPrepare
  (sequence depthRead (sequence depthFrame depthUnary))
theorem depthCounter_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 100000*(((Encoding.list Encoding.node).encode vista.nodes.toList).length+vista.nodes.size+1)^4,
      Executes depthCounter (inputCountStore vista values ell order (accepted::tail)) time
        (roundsReadyStore vista values ell order (accepted::tail)) := by
  obtain ⟨t0,b0,r0⟩ := depthPrepare_executes vista values ell order (accepted::tail)
  obtain ⟨t1,b1,r1⟩ := depthRead_executes vista values ell order valid accepted tail
  obtain ⟨t2,b2,r2⟩ := depthFrame_executes vista values ell order valid (accepted::tail)
  obtain ⟨t3,b3,r3⟩ := depthUnary_executes vista values ell order valid accepted tail
  let word := (Encoding.list Encoding.node).encode vista.nodes.toList
  let S := word.length+vista.nodes.size+1
  change t0 ≤ 20*S at b0
  change t2 ≤ 30*S at b2
  have positive : 1 ≤ S := by dsimp only [S];omega
  have sequenceSmall : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ word.length := by
    change _ ≤ (Encoding.natural.encode vista.nodes.toList.length++Encoding.sequence Encoding.node vista.nodes.toList).length
    rw [List.length_append];omega
  have readLimit : t1 ≤ 7000*S^4 := b1.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4))
  have depthBound := RealizabilityVerifier.valid_depth_lt_size vista valid
  have depthSize : (vista.node vista.bottom).level.size ≤ (vista.node vista.bottom).level :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have unaryBase : vista.nodes.size+(Encoding.natural.encode (vista.node vista.bottom).level).length+1 ≤ 3*S := by
    rw [Encoding.natural_length]
    dsimp only [S];omega
  have unaryLimit : t3 ≤ 2700*S^3 := by
    have scale (n:Nat) : 100*(3*n)^3=2700*n^3 := by ring
    exact (b3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left unaryBase 3))).trans_eq (scale S)
  have cube : S^3 ≤ S^4 := Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4 := Nat.one_le_pow _ _ positive
  exact ⟨_,by change t0+1+(t1+1+(t2+1+t3)) ≤ 100000*S^4;omega,
    r0.sequence (r1.sequence (r2.sequence r3))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def typedCheck : Routine 98 := sequence inputBottom
  (sequence inputInitial (sequence depthCounter roundScan))
def typedCheckCost (vista : Executable.Vista) (values : List Nat) (ell order : Nat) : Nat :=
  60*(((Encoding.list Encoding.natural).encode values).length+vista.nodes.size+1)+
  15000*((((Encoding.list Encoding.node).encode vista.nodes.toList).length+
    ((Encoding.list Encoding.natural).encode values).length)+ell.size+order.size+1)^5+
  100000*(((Encoding.list Encoding.node).encode vista.nodes.toList).length+vista.nodes.size+1)^4+
  3000000000000000000000000*(allRoundsSize vista values.toArray order)^25+3
def typedChecks (vista : Executable.Vista) (values : List Nat) (ell order : Nat) : Bool :=
  decide (RealizabilityVerifier.weight values.toArray vista.bottom=1) &&
    initialScanCheck vista.nodes.toList values ell order && checkedRounds vista values.toArray order
def typedResultStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  roundFile (roundInputData vista.nodes.toList values order (vista.node vista.bottom).level status
    (roundOuterData [] ![ell.bits,Encoding.vista.encode vista]))
theorem typedCheck_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (length : values.length=vista.nodes.size)
    (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ typedCheckCost vista values ell order,
      Executes typedCheck (inputCountStore vista values ell order (accepted::tail)) time
        (typedResultStore vista values ell order ((accepted && typedChecks vista values ell order)::tail)) := by
  obtain ⟨t0,b0,r0⟩ := inputBottom_executes vista values ell order valid length accepted tail
  let afterBottom := accepted && decide (RealizabilityVerifier.weight values.toArray vista.bottom=1)
  obtain ⟨t1,b1,r1⟩ := inputInitial_executes vista values ell order length afterBottom tail
  let afterInitial := afterBottom && initialScanCheck vista.nodes.toList values ell order
  obtain ⟨t2,b2,r2⟩ := depthCounter_executes vista values ell order valid afterInitial tail
  obtain ⟨t3,b3,r3⟩ := roundScan_all vista values.toArray valid
    (by simpa only [List.size_toArray] using length) order afterInitial tail ![ell.bits,Encoding.vista.encode vista]
  have final : roundFile (roundInputData vista.nodes.toList values order (vista.node vista.bottom).level
      ((afterInitial && checkedRounds vista values.toArray order)::tail)
      (roundOuterData [] ![ell.bits,Encoding.vista.encode vista]))=
      typedResultStore vista values ell order ((accepted && typedChecks vista values ell order)::tail) := by
    simp only [typedResultStore,afterInitial,afterBottom,typedChecks,Bool.and_assoc]
  rw [final] at r3
  exact ⟨_,by unfold typedCheckCost;omega,r0.sequence (r1.sequence (r2.sequence r3))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem allRoundsSize_input_bound (vista : Executable.Vista) (weights : Array Nat)
    (ell N : Nat) (valid : vista.valid=true) :
    allRoundsSize vista weights N ≤
      5*((Encoding.verifierInput.encode (vista,weights.toList,ell,N)).length+1) := by
  let L:=(Encoding.verifierInput.encode (vista,weights.toList,ell,N)).length
  have whole : L=
      ((Encoding.list Encoding.node).encode vista.nodes.toList).length+
      (Encoding.natural.encode vista.bottom).length+
      ((Encoding.list Encoding.natural).encode weights.toList).length+
      (Encoding.natural.encode ell).length+(Encoding.natural.encode N).length := by
    simp only [L,Encoding.verifierInput,Encoding.vista,Encoding.transport,
      Encoding.product,List.length_append]
    omega
  have nodes:=Encoding.vista_nodes_le_length vista
  have vistaLength : (Encoding.vista.encode vista).length ≤ L := by
    simp only [L,Encoding.verifierInput,Encoding.product,List.length_append]
    omega
  have depth:=(RealizabilityVerifier.valid_depth_lt_size vista valid).le
  have order : N.size ≤ L := by
    simp only [Encoding.natural_length] at whole
    omega
  have mass : massInputSize vista.nodes.toList weights.toList ≤ L+1 := by
    unfold massInputSize
    omega
  unfold allRoundsSize
  change _ ≤ 5*(L+1)
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def typedCoefficient : Nat := 3000000000000000000000000*5^25+2000000
private theorem typed_round_scale (size : Nat) :
    3000000000000000000000000*(5*size)^25=
      (3000000000000000000000000*5^25)*size^25 := by rw [mul_pow,Nat.mul_assoc]
private theorem typed_depth_scale (size : Nat) : 100000*(2*size)^4=1600000*size^4 := by ring
theorem typedCheckCost_input_bound (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) :
    typedCheckCost vista values ell order ≤
      Complexity.polynomial typedCoefficient 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length := by
  let L := (Encoding.verifierInput.encode (vista,values,ell,order)).length
  let B := L+1
  have whole : L=((Encoding.list Encoding.node).encode vista.nodes.toList).length+
      (Encoding.natural.encode vista.bottom).length+
      ((Encoding.list Encoding.natural).encode values).length+
      (Encoding.natural.encode ell).length+(Encoding.natural.encode order).length := by
    simp only [L,Encoding.verifierInput,Encoding.vista,Encoding.transport,Encoding.product,List.length_append]
    omega
  have nodes := Encoding.vista_nodes_le_length vista
  have vistaSmall : (Encoding.vista.encode vista).length ≤ L := by
    simp only [L,Encoding.verifierInput,Encoding.product,List.length_append];omega
  have nodeSmall : vista.nodes.size ≤ L := nodes.trans vistaSmall
  have initialBase : (((Encoding.list Encoding.node).encode vista.nodes.toList).length+
      ((Encoding.list Encoding.natural).encode values).length)+ell.size+order.size+1 ≤ B := by
    simp only [Encoding.natural_length] at whole
    dsimp only [B];omega
  have depthBase : ((Encoding.list Encoding.node).encode vista.nodes.toList).length+vista.nodes.size+1 ≤ 2*B := by
    dsimp only [B];omega
  have bottomBase : ((Encoding.list Encoding.natural).encode values).length+vista.nodes.size+1 ≤ 2*B := by
    dsimp only [B];omega
  have roundsBase := allRoundsSize_input_bound vista values.toArray ell order valid
  change allRoundsSize vista values.toArray order ≤ 5*B at roundsBase
  have initialLimit := Nat.mul_le_mul_left 15000 (Nat.pow_le_pow_left initialBase 5)
  have depthLimit := (Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left depthBase 4)).trans_eq (typed_depth_scale B)
  have roundLimit := (Nat.mul_le_mul_left 3000000000000000000000000
    (Nat.pow_le_pow_left roundsBase 25)).trans_eq (typed_round_scale B)
  have bottomLimit := Nat.mul_le_mul_left 60 bottomBase
  have positive : 1 ≤ B := by dsimp only [B];omega
  have linear : B ≤ B^25 := Nat.le_self_pow (by decide) _
  have fourth : B^4 ≤ B^25 := Nat.pow_le_pow_right positive (by decide)
  have fifth : B^5 ≤ B^25 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ B^25 := Nat.one_le_pow _ _ positive
  unfold typedCheckCost
  change _ ≤ (3000000000000000000000000*5^25+2000000)*B^25
  rw [Nat.add_mul]
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def shapeGate : Routine 98 := branchRead 85 typedCheck (skip 98)
theorem shapeGate_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) :
    ∃ time ≤ Complexity.polynomial (typedCoefficient+3) 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length,
      ∃ result : Store 98,
        Executes shapeGate
          (inputCountStore vista values ell order [countsShapeCheck values.toArray vista.nodes.size]) time result ∧
        result 1=[] ∧ result 85=[countsShapeCheck values.toArray vista.nodes.size &&
          typedChecks vista values ell order] := by
  let input := inputCountStore vista values ell order [countsShapeCheck values.toArray vista.nodes.size]
  have flag : input 85=[countsShapeCheck values.toArray vista.nodes.size] := by simp [input,inputCountStore,inputNodesStore,inputFieldsStore]
  have one : 1 ≤ ((Encoding.verifierInput.encode (vista,values,ell,order)).length+1)^25 :=
    Nat.one_le_pow _ _ (by omega)
  cases shape : countsShapeCheck values.toArray vista.nodes.size with
  | false =>
    have selected : Executes (if false then typedCheck else skip 98) input 0 input := skip_executes input
    have branch := branchRead_executes (85:Fin 100) typedCheck (skip 98) false [] input input 0
      (by simpa only [shape] using flag) selected
    refine ⟨3,?_,input,?_,?_,?_⟩
    · unfold Complexity.polynomial;rw [Nat.add_mul];omega
    · simpa only [shapeGate,input,shape] using branch
    · simp [input,inputCountStore,inputNodesStore,inputFieldsStore]
    · simp [input,inputCountStore,inputNodesStore,inputFieldsStore,shape]
  | true =>
    have length : values.length=vista.nodes.size := by
      have := ((countsShapeCheck_iff values.toArray vista.nodes.size).mp shape).1
      simpa only [List.size_toArray] using this
    obtain ⟨time,bound,run⟩ := typedCheck_executes vista values ell order valid length true []
    have runtime := bound.trans (typedCheckCost_input_bound vista values ell order valid)
    simp only [Bool.true_and] at run
    let result := typedResultStore vista values ell order [typedChecks vista values ell order]
    have selected : Executes (if true then typedCheck else skip 98) input time result := by
      change Executes typedCheck input time result
      simpa only [input,shape,result] using run
    have branch := branchRead_executes (85:Fin 100) typedCheck (skip 98) true [] input result time
      (by simpa only [shape] using flag) selected
    refine ⟨time+3,?_,result,?_,?_,?_⟩
    · unfold Complexity.polynomial at runtime ⊢;rw [Nat.add_mul];omega
    · simpa only [shapeGate,input,shape] using branch
    · simp [result,typedResultStore,roundFile]
    · simp [result,typedResultStore,roundFile,roundInputData]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
def validBody : Routine 98 := sequence inputNodes
  (sequence inputCount (sequence inputShape shapeGate))
theorem validBody_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) :
    ∃ time ≤ Complexity.polynomial (typedCoefficient+12000) 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length,
      ∃ result : Store 98,
        Executes validBody (inputFieldsStore vista values ell order [true]) time result ∧
        result 1=[] ∧ result 85=[countsShapeCheck values.toArray vista.nodes.size &&
          typedChecks vista values ell order] := by
  obtain ⟨t0,b0,r0⟩ := inputNodes_executes vista values ell order true []
  obtain ⟨t1,b1,r1⟩ := inputCount_executes vista values ell order true []
  obtain ⟨t2,b2,r2⟩ := inputShape_executes vista values ell order true []
  simp only [Bool.true_and] at r2
  obtain ⟨t3,b3,result,r3,empty,status⟩ := shapeGate_executes vista values ell order valid
  refine ⟨_,?_,result,r0.sequence (r1.sequence (r2.sequence r3)),empty,status⟩
  let B := (Encoding.verifierInput.encode (vista,values,ell,order)).length+1
  have vistaBound := verifierInput_vista_length vista values ell order
  have parts := verifierInput_node_weights_length vista values ell order
  have positive : 1 ≤ B := by dsimp only [B];omega
  have bound0 : t0 ≤ 4000*B^25 := b0.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by dsimp only [B];omega) 4).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have bound1 : t1 ≤ 1900*B^25 := b1.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by dsimp only [B];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have bound2 : t2 ≤ 5000*B^25 := b2.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by dsimp only [B];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  change t3 ≤ (typedCoefficient+3)*B^25 at b3
  have one := Nat.one_le_pow 25 B positive
  change t0+1+(t1+1+(t2+1+t3)) ≤ (typedCoefficient+12000)*B^25
  rw [Nat.add_mul] at b3 ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def validationGate : Routine 98 := branchRead 85 validBody (skip 98)
theorem validationGate_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    ∃ time ≤ Complexity.polynomial (typedCoefficient+12003) 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length,
      ∃ result : Store 98,
        Executes validationGate (inputFieldsStore vista values ell order [vista.valid]) time result ∧
        result 1=[] ∧ result 85=[checkedVerifier vista values.toArray ell order] := by
  let input := inputFieldsStore vista values ell order [vista.valid]
  have flag : input 85=[vista.valid] := by simp [input,inputFieldsStore]
  have one : 1 ≤ ((Encoding.verifierInput.encode (vista,values,ell,order)).length+1)^25 :=
    Nat.one_le_pow _ _ (by omega)
  cases valid : vista.valid with
  | false =>
    have selected : Executes (if false then validBody else skip 98) input 0 input := skip_executes input
    have branch := branchRead_executes (85:Fin 100) validBody (skip 98) false [] input input 0
      (by simpa only [valid] using flag) selected
    refine ⟨3,?_,input,?_,?_,?_⟩
    · unfold Complexity.polynomial;rw [Nat.add_mul];omega
    · simpa only [validationGate,input,valid] using branch
    · simp [input,inputFieldsStore]
    · simp [input,inputFieldsStore,checkedVerifier,valid]
  | true =>
    obtain ⟨time,bound,result,run,empty,status⟩ := validBody_executes vista values ell order valid
    have selected : Executes (if true then validBody else skip 98) input time result := by
      change Executes validBody input time result
      simpa only [input,valid] using run
    have branch := branchRead_executes (85:Fin 100) validBody (skip 98) true [] input result time
      (by simpa only [valid] using flag) selected
    refine ⟨time+3,?_,result,?_,empty,?_⟩
    · unfold Complexity.polynomial at bound ⊢;rw [Nat.add_mul] at bound ⊢;omega
    · simpa only [validationGate,input,valid] using branch
    · simpa only [checkedVerifier,valid,Bool.true_and,List.toList_toArray,typedChecks,Bool.and_assoc] using status
def canonicalCheck : Routine 98 := sequence inputSplit
  (sequence inputValidate (sequence validationGate statusOutput))
def canonicalCoefficient : Nat := typedCoefficient+225000000
theorem canonicalCheck_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    ∃ time ≤ Complexity.polynomial canonicalCoefficient 25
        (Encoding.verifierInput.encode (vista,values,ell,order)).length,
      ∃ result : Store 98,
        Executes canonicalCheck
          (inputSplitStore (Encoding.verifierInput.encode (vista,values,ell,order)) [true]) time result ∧
        result 1=[RealizabilityVerifier.verify vista values.toArray ell order] := by
  obtain ⟨t0,b0,r0⟩ := inputSplit_executes vista values ell order true []
  obtain ⟨t1,b1,r1⟩ := inputValidate_executes vista values ell order true []
  simp only [Bool.true_and] at r1
  obtain ⟨t2,b2,result,r2,empty,status⟩ := validationGate_executes vista values ell order
  obtain ⟨finish,output,answer⟩ := statusOutput_executes result _ empty status
  rw [checkedVerifier_eq] at answer
  refine ⟨_,?_,finish,r0.sequence (r1.sequence (r2.sequence output)),answer⟩
  let B := (Encoding.verifierInput.encode (vista,values,ell,order)).length+1
  have positive : 1 ≤ B := by dsimp only [B];omega
  have bound0 : t0 ≤ 6000*B^25 := b0.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right positive (by decide)))
  have vistaBound := verifierInput_vista_length vista values ell order
  have bound1 : t1 ≤ 224000000*B^25 := b1.trans (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (by dsimp only [B];omega) 6).trans
      (Nat.pow_le_pow_right positive (by decide))))
  change t2 ≤ (typedCoefficient+12003)*B^25 at b2
  have one := Nat.one_le_pow 25 B positive
  change t0+1+(t1+1+(t2+1+3)) ≤ (typedCoefficient+225000000)*B^25
  rw [Nat.add_mul] at b2 ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
def encodedVerifier (input : List Bool) : Bool :=
  match Encoding.verifierInput.decodeExact input with
  | none => false
  | some (vista,values,ell,order) => RealizabilityVerifier.verify vista values.toArray ell order
def recoveredCheck : Routine 98 := sequence inputRecover canonicalCheck
def inputGate : Routine 98 := branchRead 85 recoveredCheck (pushBit 1 false)
theorem inputGate_executes (input : List Bool) :
    ∃ time ≤ Complexity.polynomial (canonicalCoefficient+10) 25 input.length,
      ∃ result : Store 98,
        Executes inputGate (inputSyntaxStore input [(Encoding.verifierInput.decodeExact input).isSome]) time result ∧
        result 1=[encodedVerifier input] := by
  have one : 1 ≤ (input.length+1)^25 := Nat.one_le_pow _ _ (by omega)
  cases decoded : Encoding.verifierInput.decodeExact input with
  | none =>
    let start := inputSyntaxStore input [false]
    let finish := Function.update start 1 [false]
    have selected : Executes (if false then recoveredCheck else pushBit 1 false) start 1 finish := by
      change Executes (pushBit 1 false) start 1 finish
      have run := pushBit_executes (1:Fin 100) false start
      simpa only [start,finish,inputSyntaxStore,show (1:Fin 100)≠79 by decide,show (1:Fin 100)≠85 by decide,
        ite_false] using run
    have branch := branchRead_executes (85:Fin 100) recoveredCheck (pushBit 1 false) false [] start finish 1
      (by simp [start,inputSyntaxStore]) selected
    refine ⟨4,?_,finish,?_,?_⟩
    · unfold Complexity.polynomial;rw [Nat.add_mul];omega
    · simpa only [inputGate,start,decoded,Option.isSome_none] using branch
    · simp [finish,encodedVerifier,decoded]
  | some value =>
    obtain ⟨vista,values,ell,order⟩ := value
    have source := (Encoding.Codec.decodeExact_iff Encoding.verifierInput input (vista,values,ell,order)).mp decoded
    have recovery := inputRecover_executes input
    obtain ⟨time,bound,result,checking,answer⟩ := canonicalCheck_executes vista values ell order
    rw [source] at bound checking
    have selected : Executes (if true then recoveredCheck else pushBit 1 false)
        (inputSyntaxStore input [true]) (4*input.length+3+1+time) result := recovery.sequence checking
    have branch := branchRead_executes (85:Fin 100) recoveredCheck (pushBit 1 false) true []
      (inputSyntaxStore input [true]) result (4*input.length+3+1+time)
      (by simp [inputSyntaxStore]) selected
    refine ⟨4*input.length+3+1+time+3,?_,result,?_,?_⟩
    · have linear : input.length+1 ≤ (input.length+1)^25 := Nat.le_self_pow (by decide) _
      unfold Complexity.polynomial at bound ⊢
      rw [Nat.add_mul]
      omega
    · simpa only [inputGate,decoded,Option.isSome_some] using branch
    · simpa only [encodedVerifier,decoded] using answer
def totalVerifier : Routine 98 := sequence verifierBootstrap (sequence inputSyntax inputGate)
def verifierCoefficient : Nat := canonicalCoefficient+107000
theorem totalVerifier_executes (input : List Bool) :
    ∃ time ≤ Complexity.polynomial verifierCoefficient 25 input.length,
      ∃ result : Store 98,
        Executes totalVerifier (inputStore 98 input) time result ∧
        result 1=[encodedVerifier input] := by
  have bootstrap := verifierBootstrap_executes input
  obtain ⟨t0,b0,r0⟩ := inputSyntax_executes input
  obtain ⟨t1,b1,result,r1,answer⟩ := inputGate_executes input
  refine ⟨_,?_,result,bootstrap.sequence (r0.sequence r1),answer⟩
  have positive : 1 ≤ input.length+1 := by omega
  have fourth : (input.length+1)^4 ≤ (input.length+1)^25 := Nat.pow_le_pow_right positive (by decide)
  have limit := b0.trans (Nat.mul_le_mul_left 106000 fourth)
  have linear : input.length+1 ≤ (input.length+1)^25 := Nat.le_self_pow (by decide) _
  have one := Nat.one_le_pow 25 (input.length+1) positive
  unfold Complexity.polynomial at b1 ⊢
  change 9*input.length+6+1+(t0+1+t1) ≤ (canonicalCoefficient+107000)*(input.length+1)^25
  rw [Nat.add_mul] at b1 ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
theorem encodedVerifier_encode (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    encodedVerifier (Encoding.verifierInput.encode (vista,values,ell,order))=
      RealizabilityVerifier.verify vista values.toArray ell order := by
  have parsed := (Encoding.Codec.decodeExact_iff Encoding.verifierInput _ (vista,values,ell,order)).mpr rfl
  simp only [encodedVerifier,parsed]
theorem verifier_computes : ComputesIn totalVerifier.program
    (fun input=>[encodedVerifier input]) (Complexity.polynomial verifierCoefficient 25) := by
  intro input
  obtain ⟨time,bound,result,execution,answer⟩ := totalVerifier_executes input
  obtain ⟨finish,run,halt,store⟩ := execution
  exact ⟨time,finish,bound,⟨run,halt⟩,store ▸ answer⟩
def certificateMachine : Machine.Program := Compiler.compile totalVerifier.program
def certificateMachineCoefficient : Nat := 20*(verifierCoefficient+103)^2
theorem certificateMachine_computes : Complexity.ComputesCleanIn certificateMachine
    (fun input=>[encodedVerifier input]) (Complexity.polynomial certificateMachineCoefficient 52) := by
  exact Compiler.computesCleanIn_polynomial verifierCoefficient 25 verifier_computes
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem encodedVerifier_sound (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (accepted : encodedVerifier (Encoding.verifierInput.encode (vista,values,ell,order))=true) :
    vista.valid=true ∧ Realizability.Realizable ell order vista.denotes := by
  rw [encodedVerifier_encode] at accepted
  exact ⟨((RealizabilityVerifier.verify_iff_certificate vista values.toArray ell order).mp accepted).1,
    RealizabilityVerifier.verify_sound vista values.toArray ell order accepted⟩
theorem exists_encodedVerifier_iff (vista : Executable.Vista) (ell order : Nat) :
    (∃ values : List Nat, encodedVerifier (Encoding.verifierInput.encode (vista,values,ell,order))=true) ↔
      vista.valid=true ∧ Realizability.Realizable ell order vista.denotes := by
  constructor
  · rintro ⟨values,accepted⟩
    exact encodedVerifier_sound vista values ell order accepted
  · intro possible
    obtain ⟨weights,accepted⟩ := (RealizabilityVerifier.exists_verified_iff vista ell order).mpr possible
    refine ⟨weights.toList,?_⟩
    rw [encodedVerifier_encode,Array.toArray_toList]
    exact accepted
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def certificateLanguage : Complexity.Language := {input | encodedVerifier input=true}
def certificateDecision : Machine.Program :=
  Machine.compose certificateMachine Machine.booleanDecision
def certificateDecisionCoefficient : Nat :=
  Complexity.compositionCoefficient certificateMachineCoefficient 1 0
def certificateDecisionExponent : Nat := Complexity.compositionExponent 52 0
theorem certificateDecision_decides : Complexity.DecidesIn certificateDecision certificateLanguage
    (Complexity.polynomial certificateDecisionCoefficient certificateDecisionExponent) :=
  certificateMachine_computes.boolean_decides
theorem certificateLanguage_in_P : Complexity.P certificateLanguage :=
  ⟨certificateDecision,certificateDecisionCoefficient,certificateDecisionExponent,certificateDecision_decides⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCall
open Routine
def file (data : Fin 30→List Bool) : Store 128 :=
  fun r => if inside : 100 ≤ r.val then data ⟨r.val-100,by omega⟩ else []
def context : Fin 30 ↪ Fin 130 where
  toFun r := ⟨100+r.val,by omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have equal := congrArg (fun r : Fin 130=>r.val) same
    change 100+a.val=100+b.val at equal
    omega
def localRoles : Fin 100 ↪ Fin 130 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;exact Fin.ext (congrArg (fun r:Fin 130=>r.val) same)
@[simp] theorem file_context (data : Fin 30→List Bool) (r : Fin 30) :
    file data (context r)=data r := by simp [file,context]
@[simp] theorem file_local (data : Fin 30→List Bool) (r : Fin 100) :
    file data (localRoles r)=[] := by
  have outside : ¬100 ≤ (localRoles r).val := by
    change ¬100 ≤ r.val
    have := r.isLt
    omega
  simp only [file,dif_neg outside]
theorem file_update (data : Fin 30→List Bool) (r : Fin 30) (value : List Bool) :
    Function.update (file data) (context r) value=file (Function.update data r value) := by
  funext i
  by_cases inside : 100 ≤ i.val
  · by_cases same : i=context r
    · subst i;simp
    · have different : (⟨i.val-100,by omega⟩:Fin 30)≠r := by
        intro equal
        apply same
        apply Fin.ext
        have values := congrArg (fun r : Fin 30=>r.val) equal
        change i.val-100=r.val at values
        change i.val=100+r.val
        omega
      simp [file,inside,same,different]
  · have different : i≠context r := by
      intro equal
      have vals := congrArg (fun r : Fin 130=>r.val) equal
      change i.val=100+r.val at vals
      omega
    simp [file,inside,different]
end Counting.StackMachine.RealizabilityCall
end
section
namespace Counting.StackMachine.RealizabilityCall
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def clearExternal (target : Fin 30) : Routine 128 := clear (context target)
theorem clearExternal_executes (data : Fin 30→List Bool) (target : Fin 30) :
    Executes (clearExternal target) (file data) ((data target).length+1)
      (file (Function.update data target [])) := by
  have run := clear_executes (context target) (file data)
  rw [file_context,file_update] at run
  exact run
def copyExternal (source target : Fin 30) : Routine 128 :=
  ofProgram (ListPrograms.copyProgram 127 (context source) (context target) 0)
theorem copyExternal_executes (data : Fin 30→List Bool) (source target : Fin 30)
    (distinct : source≠target) :
    Executes (copyExternal source target) (file data) (5*(data source).length+2)
      (file (Function.update data target (data source++data target))) := by
  have workDifferent (r : Fin 30) : context r≠0 := by
    intro same
    have := congrArg (fun i:Fin 130=>i.val) same
    change 100+r.val=0 at this
    omega
  have run := copy_executes 127 (context source) (context target) 0
    (fun same=>distinct (context.injective same)) (workDifferent source) (workDifferent target)
    (file data) (by simp [file])
  rw [file_context,file_context,file_update] at run
  exact run
end Counting.StackMachine.RealizabilityCall
end
section
namespace Counting.StackMachine.VistaComplement
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
def readerRoles : Fin 17 ↪ Fin 130 :=
  ⟨![105,104,71,0,1,2,3,4,5,6,7,8,9,10,11,12,13],by decide⟩
def readField {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (target : Fin 30) : Routine 128 :=
  sequence (mapRegisters readerRoles parser.routine)
    (ofProgram (ListPrograms.reverseProgram 128 71 (context target)))
theorem readField_executes {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (data : Fin 30→List Bool)
    (target : Fin 30) (targetSource : target≠5) (_targetStatus : target≠4)
    (value : α) (suffix : List Bool) (accepted : Bool) (tail : List Bool)
    (source : data 5=codec.encode value++suffix) (status : data 4=accepted::tail)
    (empty : data target=[]) :
    ∃ time ≤ Complexity.polynomial parser.coefficient parser.exponent (data 5).length+
        2*(codec.encode value).length+2,
      Executes (readField parser target) (file data) time
        (file (Function.update (Function.update data 5 suffix) target (codec.encode value))) := by
  let relocated := parser.relabel readerRoles
  have work (r : Fin 130) (member : r∈relocated.work) : file data r=[] := by
    change r∈parser.work.map readerRoles at member
    obtain ⟨i,inWork,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨a,b,c⟩ := parser.separate i inWork
    fin_cases i <;> simp_all [readerRoles,file]
  obtain ⟨time,bound,parsing⟩ := relocated.executes (file data) accepted tail
    (by simpa [readerRoles,file] using status) work
  change time ≤ Complexity.polynomial parser.coefficient parser.exponent (file data 105).length at bound
  have inputAt : file data 105=codec.encode value++suffix := by simpa [file] using source
  have originalAt : file data 105=data 5 := by simp [file]
  rw [originalAt] at bound
  change Executes (mapRegisters readerRoles parser.routine) (file data) time
    (parseStore (105:Fin 130) 104 71 (file data) accepted tail (parser.effect (file data 105))) at parsing
  rw [inputAt,parser.roundtrip] at parsing
  let parsed := Function.update (Function.update (file data) 105 suffix) 71 (codec.encode value).reverse
  have parsedEq : parseStore (105:Fin 130) 104 71 (file data) accepted tail
      ⟨suffix,codec.encode value,true⟩=parsed := by
    funext r
    by_cases a:r=105 <;> by_cases b:r=104 <;> by_cases c:r=71 <;>
      simp_all [parseStore,parsed,file]
  rw [parsedEq] at parsing
  have temporary : context target≠71 := by
    intro equal;have:=congrArg (fun r:Fin 130=>r.val) equal;change 100+target.val=71 at this;omega
  have outputSource : context target≠105 := by
    intro equal;apply targetSource;apply Fin.ext
    have:=congrArg (fun r:Fin 130=>r.val) equal;change 100+target.val=105 at this;omega
  have reversing := reverse_executes 128 (71:Fin 130) (context target) temporary.symm parsed
  have fromAt : parsed 71=(codec.encode value).reverse := by simp [parsed]
  have toAt : parsed (context target)=[] := by simp [parsed,temporary,outputSource,empty]
  rw [fromAt,toAt,List.reverse_reverse,List.append_nil,List.length_reverse] at reversing
  have final : Function.update (Function.update parsed 71 []) (context target) (codec.encode value)=
      file (Function.update (Function.update data 5 suffix) target (codec.encode value)) := by
    have clearTemporary : Function.update parsed 71 []=Function.update (file data) 105 suffix := by
      funext r
      by_cases same:r=71 <;> simp_all [parsed,file]
    rw [clearTemporary]
    change Function.update (Function.update (file data) (context 5) suffix) (context target) (codec.encode value)=_
    rw [file_update,file_update]
  rw [final] at reversing
  exact ⟨_,by omega,parsing.sequence reversing⟩
end Counting.StackMachine.VistaComplement
end
section
namespace Counting.StackMachine.NetworkCertificate
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def moveExternal (source target : Fin 30) : Routine 128 :=
  sequence (copyExternal source target) (clearExternal source)
theorem moveExternal_executes (data : Fin 30→List Bool) (source target : Fin 30)
    (different : source≠target) (empty : data target=[]) :
    Executes (moveExternal source target) (file data) (6*(data source).length+4)
      (file (Function.update (Function.update data target (data source)) source [])) := by
  have copied := copyExternal_executes data source target different
  rw [empty,List.append_nil] at copied
  have cleared := clearExternal_executes (Function.update data target (data source)) source
  rw [Function.update_of_ne different] at cleared
  have result := copied.sequence cleared
  simpa only [moveExternal,show 5*(data source).length+2+1+((data source).length+1)=
    6*(data source).length+4 by omega] using result
def consumeField {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (source target : Fin 30) : Routine 128 :=
  sequence (moveExternal source 5)
    (sequence (VistaComplement.readField parser target) (moveExternal 5 source))
theorem consumeField_executes {α : Type} {codec : Encoding.Codec α}
    (parser : VerifiedParser 15 0 1 2 α codec) (data : Fin 30→List Bool)
    (source target : Fin 30) (s5 : source≠5) (s4 : source≠4)
    (t5 : target≠5) (t4 : target≠4) (ts : target≠source)
    (value : α) (suffix : List Bool) (accepted : Bool) (tail : List Bool)
    (encoded : data source=codec.encode value++suffix) (status : data 4=accepted::tail)
    (e5 : data 5=[]) (et : data target=[]) :
    ∃ time ≤ Complexity.polynomial parser.coefficient parser.exponent (data source).length+
        14*(data source).length+12,
      Executes (consumeField parser source target) (file data) time
        (file (Function.update (Function.update data source suffix) target (codec.encode value))) := by
  have moving := moveExternal_executes data source 5 s5 e5
  let d1 := Function.update (Function.update data 5 (data source)) source []
  obtain ⟨t,b,read⟩ := VistaComplement.readField_executes parser d1 target t5 t4
    value suffix accepted tail
    (by simp [d1,Ne.symm s5,encoded])
    (by simp [d1,Ne.symm s4,status])
    (by simp [d1,ts,t5,et])
  let d2 := Function.update (Function.update d1 5 suffix) target (codec.encode value)
  have restoring := moveExternal_executes d2 5 source (Ne.symm s5)
    (by simp [d2,d1,Ne.symm ts,s5])
  have d2source : d2 5=suffix := by simp [d2,Ne.symm t5]
  rw [d2source] at restoring
  have final : Function.update (Function.update d2 source (d2 5)) 5 []=
      Function.update (Function.update data source suffix) target (codec.encode value) := by
    funext r
    by_cases r5 : r=5 <;> by_cases rs : r=source <;> by_cases rt : r=target <;>
      simp_all [d2,d1]
  rw [d2source] at final
  rw [final] at restoring
  have d1source : d1 5=data source := by simp [d1,Ne.symm s5]
  rw [d1source] at b
  refine ⟨_,?_,moving.sequence (read.sequence restoring)⟩
  have lengths : (data source).length=(codec.encode value).length+suffix.length := by
    rw [encoded,List.length_append]
  omega
end Counting.StackMachine.NetworkCertificate
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initializeRead : Routine 128 := sequence (move 127 0 (context 25) 3)
  (sequence (pushBit (context 4) true) (NetworkCertificate.consumeField DagParser.nodes 25 20))
def initializeReadData (source : Executable.Vista) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (fun _=>[]) 4 [true])
    25 (Encoding.natural.encode source.bottom)) 20 ((Encoding.array Encoding.node).encode source.nodes)
def initializeReadBudget (source : Executable.Vista) : Nat :=
  Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent (Encoding.vista.encode source).length+
    20*(Encoding.vista.encode source).length+20
theorem initializeRead_executes (source : Executable.Vista) :
    ∃ time ≤ initializeReadBudget source,
      Executes initializeRead (inputStore 128 (Encoding.vista.encode source)) time
        (file (initializeReadData source)) := by
  let word := Encoding.vista.encode source
  let data : Fin 30→List Bool := Function.update (fun _=>[]) 25 word
  have moving := move_executes 127 (0:Fin 130) (context 25) 3
    (by decide) (by decide) (by decide) (inputStore 128 word) rfl
  rw [show inputStore 128 word 0=word by rfl,
    show inputStore 128 word (context 25)=[] by rfl,List.append_nil] at moving
  have moved : Function.update (Function.update (inputStore 128 word) (context 25) word) 0 []=file data := by
    funext r
    by_cases h0:r=0
    · subst r;simp [file,context]
    · by_cases h25:r=context 25
      · subst r;simp [data,context,file]
      · have nd : ∀h:100 ≤ r.val,(⟨r.val-100,by omega⟩:Fin 30)≠25 := by
          intro h same
          apply h25
          apply Fin.ext
          have sameVal := congrArg Fin.val same
          change r.val-100=25 at sameVal
          change r.val=100+25
          omega
        simp [file,data,inputStore,h0,h25]
        intro h
        exact Function.update_of_ne (nd h) word (fun _=>[])
  rw [moved] at moving
  have flag := pushBit_executes (context 4) true (file data)
  rw [file_context,show data 4=[] by simp [data],file_update] at flag
  let ready := Function.update data 4 [true]
  obtain ⟨time,bound,read⟩ := NetworkCertificate.consumeField_executes DagParser.nodes ready 25 20
    (by decide) (by decide) (by decide) (by decide) (by decide)
    source.nodes.toList (Encoding.natural.encode source.bottom) true []
    (by rfl) (by simp [ready]) (by simp [ready,data]) (by simp [ready,data])
  have final : Function.update (Function.update ready 25 (Encoding.natural.encode source.bottom))
      20 ((Encoding.list Encoding.node).encode source.nodes.toList)=initializeReadData source := by
    funext r
    fin_cases r <;> simp [ready,data,initializeReadData,Encoding.array,Encoding.transport]
  rw [final] at read
  have encoded : ready 25=word := by simp [ready,data]
  rw [encoded] at bound
  exact ⟨_,by dsimp only [initializeReadBudget,word] at *;omega,moving.sequence (flag.sequence read)⟩
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initializeCountRoles : FullListWorkspace 113 :=
  ⟨![126,104,0,1,123,2,3,4,5,6,7,8,9,10,11,12,13],by decide⟩
def initializeCount : Routine 128 := sequence (copyExternal 20 26)
  (sequence (readListHeader 113 initializeCountRoles)
    (sequence (clearExternal 26) (copyExternal 23 24)))
def initializeCountData (data : Fin 30→List Bool) (nodes : Array Executable.Node) : Fin 30→List Bool :=
  Function.update (Function.update data 23 (List.replicate nodes.size true)) 24 (List.replicate nodes.size true)
theorem initializeCount_executes (data : Fin 30→List Bool) (nodes : Array Executable.Node)
    (encoded : data 20=(Encoding.array Encoding.node).encode nodes) (flag : data 4=[true])
    (e23 : data 23=[]) (e24 : data 24=[]) (e26 : data 26=[]) :
    ∃ time ≤ 1900*((data 20).length+1)^3,
      Executes initializeCount (file data) time (file (initializeCountData data nodes)) := by
  have copied := copyExternal_executes data 20 26 (by decide)
  rw [e26,List.append_nil] at copied
  let a := Function.update data 26 (data 20)
  obtain ⟨th,bh,rh⟩ := readListHeader_canonical 113 initializeCountRoles (file a) true []
    (by simp [initializeCountRoles,file,a,flag])
    (by intro i member;fin_cases i <;> simp_all [initializeCountRoles,file,a])
    Encoding.node Encoding.node_positive_length nodes.toList []
    (by simp [initializeCountRoles,file,a,encoded,Encoding.array,Encoding.transport])
  have source : file a (initializeCountRoles 0)=data 20 := by simp [initializeCountRoles,file,a]
  rw [source] at bh
  let b := Function.update (Function.update a 26 (Encoding.sequence Encoding.node nodes.toList))
    23 (List.replicate nodes.size true)
  have readOutput : Function.update (Function.update (file a) (initializeCountRoles 0)
      (Encoding.sequence Encoding.node nodes.toList++[]))
      (initializeCountRoles 4) (List.replicate nodes.toList.length true)=file b := by
    change Function.update (Function.update (file a) (context 26) _) (context 23) _=_
    simp only [List.append_nil,Array.length_toList,file_update,b]
  rw [readOutput] at rh
  have cleared := clearExternal_executes b 26
  have payload : b 26=Encoding.sequence Encoding.node nodes.toList := by simp [b]
  rw [payload] at cleared
  let c := Function.update b 26 []
  have duplicated := copyExternal_executes c 23 24 (by decide)
  rw [show c 23=List.replicate nodes.size true by simp [c,b],
    show c 24=[] by simp [c,b,a,e24],List.append_nil,List.length_replicate] at duplicated
  have final : Function.update c 24 (List.replicate nodes.size true)=initializeCountData data nodes := by
    funext r
    fin_cases r <;> simp [initializeCountData,c,b,a,e26]
  rw [final] at duplicated
  refine ⟨_,?_,copied.sequence (rh.sequence (cleared.sequence duplicated))⟩
  have count := Encoding.array_size_le_length Encoding.node nodes (fun node _=>Encoding.node_positive_length node)
  have payloadLength : (Encoding.sequence Encoding.node nodes.toList).length ≤ (data 20).length := by
    rw [encoded]
    simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append]
    omega
  rw [←encoded] at count
  have linear : (data 20).length+1 ≤ ((data 20).length+1)^3 := Nat.le_self_pow (by decide) _
  omega
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
theorem zeroMapping_payload (n : Nat) :
    Encoding.sequence Encoding.natural (List.replicate n 0)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,Encoding.sequence,ih]
    rfl
def initializeMappingRoles : PowerWorkspace 125 := ⟨![123,101,0,1,2],by decide⟩
def initializeMapping : Routine 128 := sequence (copyExternal 23 26)
  (sequence (repeatBit (context 26) (context 1) false)
    (sequence (emitNatural 125 initializeMappingRoles)
      (sequence (pushBit (context 2) false) (clearExternal 4))))
def initializeMappingData (data : Fin 30→List Bool) (n : Nat) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update data
    1 ((Encoding.array Encoding.natural).encode (Array.replicate n 0)))
    2 ((Encoding.array Encoding.node).encode #[])) 4 []
theorem initializeMapping_executes (data : Fin 30→List Bool) (n : Nat)
    (count : data 23=List.replicate n true) (flag : data 4=[true])
    (e1 : data 1=[]) (e2 : data 2=[]) (e26 : data 26=[]) :
    ∃ time ≤ 40*(n+1)^2,
      Executes initializeMapping (file data) time (file (initializeMappingData data n)) := by
  have copied := copyExternal_executes data 23 26 (by decide)
  rw [count,e26,List.append_nil,List.length_replicate] at copied
  let a := Function.update data 26 (List.replicate n true)
  have repeated := repeatBit_executes (context 26) (context 1) false (by decide) (file a)
  rw [file_context,file_context,show a 26=List.replicate n true by simp [a],
    show a 1=[] by simp [a,e1],List.length_replicate,List.append_nil,file_update,file_update] at repeated
  let b := Function.update (Function.update a 26 []) 1 (List.replicate n false)
  obtain ⟨te,be,re⟩ := emitNatural_executes 125 initializeMappingRoles (file b)
    (by simp [initializeMappingRoles,file]) (by simp [initializeMappingRoles,file])
    (by simp [initializeMappingRoles,file])
  have counter : file b (initializeMappingRoles 0)=List.replicate n true := by
    simp [initializeMappingRoles,file,b,a,count]
  rw [counter,List.length_replicate] at be re
  have target : file b (initializeMappingRoles 1)=List.replicate n false := by
    simp [initializeMappingRoles,file,b]
  rw [target] at re
  have encoding : Encoding.natural.encode n++List.replicate n false=
      (Encoding.array Encoding.natural).encode (Array.replicate n 0) := by
    simp [Encoding.array,Encoding.transport,Encoding.list,zeroMapping_payload]
  rw [encoding] at re
  change Executes (emitNatural 125 initializeMappingRoles) (file b) te
    (Function.update (file b) (context 1) ((Encoding.array Encoding.natural).encode (Array.replicate n 0))) at re
  rw [file_update] at re
  let c := Function.update b 1 ((Encoding.array Encoding.natural).encode (Array.replicate n 0))
  have pool := pushBit_executes (context 2) false (file c)
  rw [file_context,show c 2=[] by simp [c,b,a,e2],file_update] at pool
  let d := Function.update c 2 [false]
  have cleared := clearExternal_executes d 4
  rw [show d 4=[true] by simp [d,c,b,a,flag],List.length_singleton] at cleared
  have final : Function.update d 4 []=initializeMappingData data n := by
    funext r
    fin_cases r <;> simp [initializeMappingData,d,c,b,a,e26,Encoding.array,Encoding.transport,
      Encoding.list,Encoding.natural,Encoding.sequence,Encoding.frame]
  rw [final] at cleared
  refine ⟨_,?_,copied.sequence (repeated.sequence (re.sequence (pool.sequence cleared)))⟩
  nlinarith only [be]
end Counting.StackMachine.DagUpdate.Canonical
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initializeCanonical : Routine 128 := sequence initializeRead (sequence initializeCount initializeMapping)
def initializeData (source : Executable.Vista) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (fun _=>[]) 20 ((Encoding.array Encoding.node).encode source.nodes))
    1 ((Encoding.array Encoding.natural).encode (Array.replicate source.nodes.size 0)))
    2 ((Encoding.array Encoding.node).encode #[]))
    23 (List.replicate source.nodes.size true))
    24 (List.replicate source.nodes.size true))
    25 (Encoding.natural.encode source.bottom)
def initializeCoefficient : Nat := DagParser.nodes.coefficient+2000
theorem initialize_executes (source : Executable.Vista) :
    ∃ time ≤ initializeCoefficient*((Encoding.vista.encode source).length+1)^4,
      Executes initializeCanonical (inputStore 128 (Encoding.vista.encode source)) time (file (initializeData source)) := by
  obtain ⟨tr,br,rr⟩ := initializeRead_executes source
  let a := initializeReadData source
  obtain ⟨tc,bc,rc⟩ := initializeCount_executes a source.nodes
    (by simp [a,initializeReadData]) (by simp [a,initializeReadData])
    (by simp [a,initializeReadData]) (by simp [a,initializeReadData]) (by simp [a,initializeReadData])
  let b := initializeCountData a source.nodes
  obtain ⟨tm,bm,rm⟩ := initializeMapping_executes b source.nodes.size
    (by simp [b,initializeCountData]) (by simp [b,initializeCountData,a,initializeReadData])
    (by simp [b,initializeCountData,a,initializeReadData])
    (by simp [b,initializeCountData,a,initializeReadData])
    (by simp [b,initializeCountData,a,initializeReadData])
  have final : initializeMappingData b source.nodes.size=initializeData source := by
    funext r
    fin_cases r <;> simp [initializeMappingData,b,initializeCountData,a,initializeReadData,initializeData]
  rw [final] at rm
  refine ⟨_,?_,rr.sequence (rc.sequence rm)⟩
  let L := (Encoding.vista.encode source).length
  have a20 : a 20=(Encoding.array Encoding.node).encode source.nodes := by simp [a,initializeReadData]
  rw [a20] at bc
  have poolBound : ((Encoding.array Encoding.node).encode source.nodes).length ≤ L := by
    dsimp only [L]
    simp only [Encoding.vista,Encoding.transport,Encoding.product,List.length_append,
      Encoding.array,Encoding.transport]
    omega
  have nBound : source.nodes.size ≤ L :=
    (Encoding.array_size_le_length Encoding.node source.nodes (fun node _=>Encoding.node_positive_length node)).trans poolBound
  have positive : 1 ≤ L+1 := by omega
  have p3 : (L+1)^3 ≤ (L+1)^4 := Nat.pow_le_pow_right positive (by decide)
  have p2 : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right positive (by decide)
  have linear : L+1 ≤ (L+1)^4 := Nat.le_self_pow (by decide) _
  have cb : tc ≤ 1900*(L+1)^4 := bc.trans ((Nat.mul_le_mul_left 1900
    (Nat.pow_le_pow_left (Nat.add_le_add_right poolBound 1) 3)).trans (Nat.mul_le_mul_left 1900 p3))
  have mb : tm ≤ 40*(L+1)^4 := bm.trans ((Nat.mul_le_mul_left 40
    (Nat.pow_le_pow_left (Nat.add_le_add_right nBound 1) 2)).trans (Nat.mul_le_mul_left 40 p2))
  have parser := Nat.mul_le_mul_left DagParser.nodes.coefficient
    (Nat.pow_le_pow_right positive (by decide : DagParser.nodes.exponent ≤ 4))
  change DagParser.nodes.coefficient*(L+1)^DagParser.nodes.exponent ≤ DagParser.nodes.coefficient*(L+1)^4 at parser
  change tr ≤ DagParser.nodes.coefficient*(L+1)^DagParser.nodes.exponent+20*L+20 at br
  change _ ≤ (DagParser.nodes.coefficient+2000)*(L+1)^4
  rw [Nat.add_mul]
  omega
end Counting.StackMachine.DagUpdate.Canonical
end


