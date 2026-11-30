-- Prove2me | Definitions.hex_af.hex_0f.Def_ADDN_A05_016
-- name    : ADDN_A05_016
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:29:24.886621+00:00
-- url     : https://prove2.me/theorems/af0f9c30-e95d-5016-9f0b-ba087ae8d396
-- title:
--   ADDN library part A05_016
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.GaussianSerializedBounds`, `Counting.GaussianEquationCheck`, `Counting.GaussianSolveLinearSpec`, `Counting.StackGaussianAugmentVector`, `Counting.StackRealizabilitySupplyPreserved`, `Counting.StackRealizabilityDemandPreserved`, `Counting.StackRealizabilityMassFile`, `Counting.StackRealizabilityMassPrepare`, `Counting.StackRealizabilityMassCalculate`, `Counting.StackRealizabilityMassSpec`, `Counting.StackRealizabilityMassInputBounds`, `Counting.StackAuditBalanceAt`, `Counting.StackAuditBalanceGuard`, `Counting.StackAuditBalanceBank`, `Counting.StackAuditBalanceBody`, `Counting.StackAuditBalanceSelect`, `Counting.StackAuditBalanceChoice`, `Counting.StackAuditBalanceItem`, `Counting.StackAuditBalanceLoop`, `Counting.AuditBalanceLoopSpec`, `Counting.StackAuditBalanceLevel` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A04_006`, `Definitions.Def_ADDN_A04_011`, `Definitions.Def_ADDN_A04_023`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_9c.hex_a7.Def_ADDN_A04_006
import Definitions.hex_3f.hex_4b.Def_ADDN_A04_011
import Definitions.hex_cd.hex_e5.Def_ADDN_A04_023
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
open DirectedCounting.GaussianGeneratorCompleteness
open StoredGaussian
variable {q : Nat}
theorem encoded_sequence_length_le {α : Type} (codec : Encoding.Codec α)
    (values : List α) (bound : Nat)
    (bounded : ∀ value ∈ values,(codec.encode value).length ≤ bound) :
    (Encoding.sequence codec values).length ≤ values.length*bound := by
  induction values with
  | nil => simp [Encoding.sequence]
  | cons value rest ih =>
    have head := bounded value List.mem_cons_self
    have tail := ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
    simp only [Encoding.sequence,List.length_append,List.length_cons]
    nlinarith
theorem augmentedRow_bits (system : RationalSystem q) (bound : Nat)
    (bounded : SystemBound bound system) (row : Fin q) :
    ∀ value ∈ augmentedRow system row,rationalBits value ≤ bound := by
  intro value member
  simp only [augmentedRow,List.mem_append,List.mem_ofFn,List.mem_singleton] at member
  rcases member with ⟨column,rfl⟩ | rfl
  · exact bounded row (some column)
  · exact bounded row none
theorem rationalRow_encoded_bound (row : List Rat) (bound : Nat)
    (bounded : ∀ value ∈ row,rationalBits value ≤ bound) :
    (Encoding.rationalRow.encode row).length ≤ 10*(row.length+1)*(bound+1) := by
  have fields := encoded_sequence_length_le (Encoding.framed Encoding.rational) row (4*bound+7) (by
    intro value member
    have h := bounded value member
    simp only [Encoding.framed_length,Encoding.rational_length]
    dsimp only [rationalBits] at h
    omega)
  have size := (show row.length.size ≤ row.length from Nat.size_le.mpr Nat.lt_two_pow_self)
  change (Encoding.natural.encode row.length++Encoding.sequence (Encoding.framed Encoding.rational) row).length ≤ _
  simp only [List.length_append,Encoding.natural_length]
  nlinarith
theorem augmentedMatrix_encoded_bound (system : RationalSystem q) (bound : Nat)
    (bounded : SystemBound bound system) :
    (Encoding.rationalMatrix.encode (augmentedMatrix system)).length ≤ 40*(q+1)^2*(bound+1) := by
  have rows : ∀ row ∈ augmentedMatrix system,
      (Encoding.rationalRow.encode row).length ≤ 10*(q+2)*(bound+1) := by
    intro row member
    obtain ⟨index,rfl⟩ := List.mem_ofFn.mp member
    simpa only [augmentedRow_length] using
      rationalRow_encoded_bound (augmentedRow system index) bound (augmentedRow_bits system bound bounded index)
  have fields := encoded_sequence_length_le (Encoding.framed Encoding.rationalRow)
    (augmentedMatrix system) (20*(q+2)*(bound+1)+1) (by
      intro row member
      rw [Encoding.framed_length]
      have h := rows row member
      nlinarith)
  simp only [augmentedMatrix_length] at fields
  have size := (show q.size ≤ q from Nat.size_le.mpr Nat.lt_two_pow_self)
  change (Encoding.natural.encode (augmentedMatrix system).length++
    Encoding.sequence (Encoding.framed Encoding.rationalRow) (augmentedMatrix system)).length ≤ _
  simp only [List.length_append,Encoding.natural_length,augmentedMatrix_length]
  nlinarith
def operationWordBound (q bound : Nat) : Nat := 4*(q+1)+2*bound+12
theorem rowOp_encoded_bound (operation : RowOp q) (bound : Nat)
    (bounded : OperationBound bound operation) :
    (Encoding.rawRowOp.encode (RawRowOp.ofRowOp operation)).length ≤ operationWordBound q bound := by
  cases operation with
  | swap first second =>
    have a := ((show first.val.size ≤ first.val from Nat.size_le.mpr Nat.lt_two_pow_self)).trans (Nat.le_of_lt first.isLt)
    have b := ((show second.val.size ≤ second.val from Nat.size_le.mpr Nat.lt_two_pow_self)).trans (Nat.le_of_lt second.isLt)
    simp [RawRowOp.ofRowOp,Encoding.rawRowOp_swap,Encoding.natural_length,
      Encoding.rational_length,List.length_append,operationWordBound]
    omega
  | scale row factor =>
    have a := ((show row.val.size ≤ row.val from Nat.size_le.mpr Nat.lt_two_pow_self)).trans (Nat.le_of_lt row.isLt)
    change rationalBits factor ≤ bound at bounded
    simp only [RawRowOp.ofRowOp,Encoding.rawRowOp_scale,Encoding.natural_length,
      Encoding.rational_length,List.length_append,operationWordBound]
    norm_num
    dsimp only [rationalBits] at bounded
    omega
  | add target source factor =>
    have a := ((show target.val.size ≤ target.val from Nat.size_le.mpr Nat.lt_two_pow_self)).trans (Nat.le_of_lt target.isLt)
    have b := ((show source.val.size ≤ source.val from Nat.size_le.mpr Nat.lt_two_pow_self)).trans (Nat.le_of_lt source.isLt)
    change rationalBits factor ≤ bound at bounded
    simp only [RawRowOp.ofRowOp,Encoding.rawRowOp_add,Encoding.natural_length,show Nat.size 2=2 from by decide,
      Encoding.rational_length,List.length_append,operationWordBound]
    norm_num
    dsimp only [rationalBits] at bounded
    omega
theorem operations_encoded_bound (operations : List (RowOp q)) (bound : Nat)
    (bounded : ∀ operation ∈ operations,OperationBound bound operation) :
    (Encoding.gaussianOpsRev (operations.map RawRowOp.ofRowOp)).length ≤
      operations.length*(2*operationWordBound q bound+1) := by
  have result := encoded_sequence_length_le (Encoding.framed Encoding.rawRowOp)
    (operations.map RawRowOp.ofRowOp) (2*operationWordBound q bound+1) (by
      intro raw member
      obtain ⟨operation,present,rfl⟩ := List.mem_map.mp member
      rw [Encoding.framed_length]
      have h := rowOp_encoded_bound operation bound (bounded operation present)
      omega)
  simpa only [Encoding.gaussianOpsRev,List.length_map] using result
theorem actual_partial_pivot_encoded_bound (original : Augmented q ℤ)
    (permutation : Fin q → Fin q) (state : GaussianState q) (pivot : Fin q) (rows : List (Fin q))
    (invariant : BasisInvariant original permutation pivot.val state.system)
    (ok : state.ok=true) (nonzero : state.system.coeff pivot pivot ≠ 0)
    (M : Nat) (bounded : ∀ i c,(original i c).natAbs ≤ M) :
    (Encoding.rationalMatrix.encode (augmentedMatrix (RationalSystem.eliminateRows pivot rows
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system)).length ≤
      40*(q+1)^2*(intermediateBound q M+1) :=
  augmentedMatrix_encoded_bound _ _
    (actual_partial_pivot_bound original permutation state pivot rows invariant ok nonzero M bounded)
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianEquationCheck
open GaussianNormalMatrix
def vector (solution : List Rat) : List Rat := solution++[-1]
def accepts (rows : List (List Rat)) (solution : List Rat) : Bool :=
  rows.all (fun row => decide (dot row solution=0))
theorem dot_append_last (left right : List Rat) (same : left.length=right.length) (a b : Rat) :
    dot (left++[a]) (right++[b])=dot left right+a*b := by
  simp only [dot,List.zipWith_append same,List.zipWith_cons_cons,List.zipWith_nil_left,
    List.sum_append,List.sum_cons,List.sum_nil,add_zero]
theorem augmented_dot (width : Nat) (row : Executable.Equation) (solution : Fin width → Rat) :
    dot (equationRow width row) (vector (List.ofFn solution))=
      ((List.finRange width).map (fun i => (row.1[i.val]?.getD 0)*solution i)).sum-row.2 := by
  rw [equationRow,vector,dot_append_last _ _ (by simp),original_equation_dot]
  ring
theorem accepts_original (width : Nat) (rows : List Executable.Equation) (solution : Fin width → Rat) :
    accepts (equationMatrix width rows) (vector (List.ofFn solution))=
      rows.all (fun row =>
        ((List.finRange width).map (fun i => (row.1[i.val]?.getD 0)*solution i)).sum == row.2) := by
  simp only [accepts,equationMatrix,List.all_map,Function.comp_def,augmented_dot,sub_eq_zero]
  rfl
@[simp] theorem vector_length (solution : List Rat) : (vector solution).length=solution.length+1 := by
  simp [vector]
end Counting.GaussianEquationCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianSolveLinear
open GaussianNormalMatrix GaussianEquationCheck Executable GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
def result (width : Nat) (rows : List Equation) : Option (List Rat) := do
  let solution ← StoredGaussian.solve? (normalSystem width rows)
  if accepts (equationMatrix width rows) (vector (List.ofFn solution)) then
    some (List.ofFn solution) else none
theorem result_eq_solveLinear (width : Nat) (rows : List Equation) (sized : RowsSized width rows) :
    result width rows=(solveLinear? width rows).map Array.toList := by
  have widths : rows.all (fun row=>row.1.size==width)=true := by
    apply List.all_eq_true.mpr
    intro row member
    simp [sized row member]
  unfold result solveLinear?
  rw [widths]
  simp only [Bool.not_true]
  cases found : StoredGaussian.solve? (normalSystem width rows) with
  | none => rfl
  | some solution =>
    simp only [bind,Option.bind_some,accepts_original]
    split <;> simp [List.ofFn_eq_map]
theorem normal_integral (width : Nat) (rows : List Equation)
    (coeffIntegral : ∀ r i,(rowMatrix width rows r i).den=1)
    (rhsIntegral : ∀ r,(rowRhs rows r).den=1) :
    ∀ row column,(augmented (normalSystem width rows) row column).den=1 := by
  intro row column
  cases column with
  | none => simp [augmented,GaussianBits.normal_rhs_cast width rows coeffIntegral rhsIntegral]
  | some column => simp [augmented,GaussianBits.normal_coeff_cast width rows coeffIntegral]
end Counting.GaussianSolveLinear
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianAugmentVector
open Routine EncodingPrograms
private theorem sequence_append {α:Type} (codec : Encoding.Codec α) (left right : List α) :
    Encoding.sequence codec (left++right)=Encoding.sequence codec left++Encoding.sequence codec right := by
  induction left with
  | nil => rfl
  | cons value rest ih => simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
def file (source output header : List Bool) : Fin 5 → List Bool := ![source,output,header,[],[]]
abbrev routine : Routine 3 := sequence (ofProgram (unframeProgram 2 0 2 3))
  (sequence (prepend 1 (Encoding.frame (Encoding.rational.encode (-1))))
    (sequence (move 2 0 1 3) (sequence (DagValidation.incrementRoutine 2 4 2 3)
      (frameRoutine 2 2 1 3))))
theorem executes (values : List Rat) :
    ∃ time ≤ 100*((Encoding.rationalRow.encode values).length+1),
      Executes routine (file (Encoding.rationalRow.encode values) [] []) time
        (file [] (Encoding.rationalRow.encode (GaussianEquationCheck.vector values)) []) := by
  let fields := Encoding.sequence (Encoding.framed Encoding.rational) values
  let last := Encoding.frame (Encoding.rational.encode (-1))
  let input := file (Encoding.rationalRow.encode values) [] []
  let parsed := file fields [] values.length.bits
  let seeded := file fields last values.length.bits
  let moved := file [] (fields++last) values.length.bits
  let incremented := file [] (fields++last) (values.length+1).bits
  have a := unframe_canonical_executes 2 (0:Fin 5) 2 3 (by decide) (by decide) (by decide)
    input values.length.bits fields rfl rfl
  have aStore : Function.update (Function.update input 0 fields) 2 (values.length.bits++[])=parsed := by
    funext r;fin_cases r <;> simp [input,parsed,file]
  change Executes _ input (5*values.length.bits.length+2)
    (Function.update (Function.update input 0 fields) 2 (values.length.bits++[])) at a
  rw [aStore] at a
  have b := prepend_executes (registers:=3) 1 last parsed
  have bStore : Function.update parsed 1 (last++parsed 1)=seeded := by
    funext r;fin_cases r <;> simp [parsed,seeded,file]
  rw [bStore] at b
  have c := move_executes 2 (0:Fin 5) 1 3 (by decide) (by decide) (by decide) seeded rfl
  have cStore : Function.update (Function.update seeded 1 (seeded 0++seeded 1)) 0 []=moved := by
    funext r;fin_cases r <;> simp [seeded,moved,file]
  rw [cStore] at c
  change Executes _ seeded (6*fields.length+4) moved at c
  obtain ⟨incrementTime,incrementBound,d⟩ := DagValidation.increment_natural 2 (4:Fin 5) 2 3
    (by decide) (by decide) (by decide) moved rfl rfl values.length rfl
  have dStore : Function.update moved 2 (values.length+1).bits=incremented := by
    funext r;fin_cases r <;> simp [moved,incremented,file]
  rw [dStore] at d
  have e := frame_executes 2 (2:Fin 5) 1 3 (by decide) (by decide) (by decide) incremented rfl
  have output : frameResult 2 2 1 3 incremented=
      file [] (Encoding.rationalRow.encode (GaussianEquationCheck.vector values)) [] := by
    have fieldsAppend : Encoding.sequence (Encoding.framed Encoding.rational) (values++[-1])=fields++last := by
      simp only [sequence_append,Encoding.sequence,Encoding.framed,List.append_nil,fields,last]
    funext r;fin_cases r <;> simp [frameResult,incremented,file,GaussianEquationCheck.vector,
      Encoding.rationalRow,Encoding.list,Encoding.natural,fieldsAppend]
  rw [output] at e
  change Executes _ incremented (5*(values.length+1).bits.length+4) _ at e
  have countBound := Encoding.framedList_count_le Encoding.rational values
  have bitsBound : values.length.size≤ values.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have nextBits : (values.length+1).size≤ values.length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have inputLength : (Encoding.rationalRow.encode values).length=2*values.length.size+1+fields.length := by
    change (Encoding.natural.encode values.length++fields).length=_
    simp [Encoding.natural_length]
  have lastLength : last.length=15 := by decide
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  simp only [Encoding.bits_length]
  rw [lastLength]
  change values.length≤ (Encoding.rationalRow.encode values).length at countBound
  omega
end Counting.StackMachine.GaussianAugmentVector
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def supplyPassRoles : Fin 30 ↪ Fin 36 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 36 => r.val) same
def supplyPassBody : Routine 34 := mapRegisters supplyPassRoles supplyPrefix
def supplyPreserved : Routine 34 := preservedPass supplyPassBody
theorem supplyPreserved_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e17 : store 17=[]) (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[]) (e33 : store 33=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 34=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 35=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 26=total.bits) :
    ∃ time ≤ 1800000*((store 34).length+(store 35).length+total.size+target.size+(old+1).size+1)^9,
      Executes supplyPreserved store time
        (Function.update store 26 (total+supplyRangeSum nodes target old 0 values).bits) := by
  let prepared := preparedPassStore store
  let localStore : Store 28 := prepared ∘ supplyPassRoles
  have localWork (r : Fin 30) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    have n17 : supplyPassRoles r≠17 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=17 at equal
      omega
    have n20 : supplyPassRoles r≠20 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=20 at equal
      omega
    have ne1 : supplyPassRoles r≠1 := by
      intro same
      apply different
      apply Fin.ext
      exact congrArg (fun r : Fin 36 => r.val) same
    have actual := work (supplyPassRoles r) small ne1
    simpa only [localStore,Function.comp_apply,prepared,preparedPassStore,
      Function.update_of_ne n20,Function.update_of_ne n17] using actual
  obtain ⟨time,bound,run⟩ := supplyPrefix_executes localStore accepted tail
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using status) localWork
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e18)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e19)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e23)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e24)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e27)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e28)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using e29)
    nodes values length nodeSuffix weightSuffix
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using nodeInput)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using weightInput)
    target old total
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using level)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using parent)
    (by simpa [localStore,prepared,preparedPassStore,supplyPassRoles] using accumulator)
  let scanned := Function.update (Function.update (Function.update prepared
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    26 (total+supplyRangeSum nodes target old 0 values).bits
  have scanRun : Executes supplyPassBody prepared time scanned := by
    apply relocate_executes_frame supplyPrefix supplyPassRoles prepared scanned localStore _ time rfl _ _ run
    · intro r
      fin_cases r <;> simp [scanned,supplyPrefixStore,localStore,supplyPassRoles]
    · intro r outside
      have n17 : r≠17 := by intro same;subst r;exact outside 17 rfl
      have n20 : r≠20 := by intro same;subst r;exact outside 20 rfl
      have n26 : r≠26 := by intro same;subst r;exact outside 26 rfl
      simp [scanned,n17,n20,n26]
  have execution := preservedPass_executes supplyPassBody store scanned time e17 e20 e33 scanRun
  have final : finishedPassStore scanned=Function.update store 26
      (total+supplyRangeSum nodes target old 0 values).bits := by
    funext r
    fin_cases r <;> simp [finishedPassStore,scanned,prepared,preparedPassStore,e17,e20]
  rw [final] at execution
  have nodeLimit : (scanned 17).length ≤ (store 34).length := by
    simp only [scanned,Function.update_of_ne (by decide : (17:Fin 36)≠26),
      Function.update_of_ne (by decide : (17:Fin 36)≠20),Function.update_self,nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length ≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append]
    omega
  have weightLimit : (scanned 20).length ≤ (store 35).length := by
    simp [scanned,weightInput]
  change time ≤ 1700000*((store 34).length+(store 35).length+total.size+target.size+(old+1).size+1)^9 at bound
  let S := (store 34).length+(store 35).length+total.size+target.size+(old+1).size+1
  have linear : S ≤ S^9 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^9 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 1800000*S^9;dsimp only [S] at linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def demandPassRoles : Fin 32 ↪ Fin 36 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 36 => r.val) same
def demandPassBody : Routine 34 := mapRegisters demandPassRoles demandPrefix
def demandPreserved : Routine 34 := preservedPass demandPassBody
theorem demandPreserved_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e17 : store 17=[]) (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[]) (e30 : store 30=[]) (e31 : store 31=[]) (e33 : store 33=[])
    (nodes : List Executable.Node) (sorted : ∀node∈nodes, Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 34=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 35=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=old.bits)
    (accumulator : store 26=total.bits) :
    ∃ time ≤ 94000000*((store 34).length+(store 35).length+total.size+target.size+old.size+1)^15,
      Executes demandPreserved store time
        (Function.update store 26 (total+demandRangeSum nodes target old 0 values).bits) := by
  let prepared := preparedPassStore store
  let localStore : Store 30 := prepared ∘ demandPassRoles
  have localWork (r : Fin 32) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    have n17 : demandPassRoles r≠17 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=17 at equal
      omega
    have n20 : demandPassRoles r≠20 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=20 at equal
      omega
    have ne1 : demandPassRoles r≠1 := by
      intro same
      apply different
      apply Fin.ext
      exact congrArg (fun r : Fin 36 => r.val) same
    have actual := work (demandPassRoles r) small ne1
    simpa only [localStore,Function.comp_apply,prepared,preparedPassStore,
      Function.update_of_ne n20,Function.update_of_ne n17] using actual
  obtain ⟨time,bound,run⟩ := demandPrefix_executes localStore accepted tail
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using status) localWork
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e18)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e19)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e23)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e24)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e27)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e28)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e29)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e30)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using e31)
    nodes sorted values length nodeSuffix weightSuffix
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using nodeInput)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using weightInput)
    target old total
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using level)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using parent)
    (by simpa [localStore,prepared,preparedPassStore,demandPassRoles] using accumulator)
  let scanned := Function.update (Function.update (Function.update prepared
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    26 (total+demandRangeSum nodes target old 0 values).bits
  have scanRun : Executes demandPassBody prepared time scanned := by
    apply relocate_executes_frame demandPrefix demandPassRoles prepared scanned localStore _ time rfl _ _ run
    · intro r
      fin_cases r <;> simp [scanned,demandPrefixStore,localStore,demandPassRoles]
    · intro r outside
      have n17 : r≠17 := by intro same;subst r;exact outside 17 rfl
      have n20 : r≠20 := by intro same;subst r;exact outside 20 rfl
      have n26 : r≠26 := by intro same;subst r;exact outside 26 rfl
      simp [scanned,n17,n20,n26]
  have execution := preservedPass_executes demandPassBody store scanned time e17 e20 e33 scanRun
  have final : finishedPassStore scanned=Function.update store 26
      (total+demandRangeSum nodes target old 0 values).bits := by
    funext r
    fin_cases r <;> simp [finishedPassStore,scanned,prepared,preparedPassStore,e17,e20]
  rw [final] at execution
  have nodeLimit : (scanned 17).length ≤ (store 34).length := by
    simp only [scanned,Function.update_of_ne (by decide : (17:Fin 36)≠26),
      Function.update_of_ne (by decide : (17:Fin 36)≠20),Function.update_self,nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length ≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append]
    omega
  have weightLimit : (scanned 20).length ≤ (store 35).length := by
    simp [scanned,weightInput]
  change time ≤ 93000000*((store 34).length+(store 35).length+total.size+target.size+old.size+1)^15 at bound
  let S := (store 34).length+(store 35).length+total.size+target.size+old.size+1
  have linear : S ≤ S^15 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 94000000*S^15;dsimp only [S] at linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def massFile (source weights level parent query status child accumulator saved : List Bool) : Store 40 :=
  fun r => if r=1 then status else if r=21 then child else if r=22 then level
    else if r=25 then parent else if r=26 then accumulator else if r=34 then source
    else if r=35 then weights else if r=36 then query else if r=37 then saved else []
def massRoles : Fin 36 ↪ Fin 42 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 42 => r.val) same
def massChild : Routine 40 := mapRegisters massRoles childPreserved
def massSupply : Routine 40 := mapRegisters massRoles supplyPreserved
def massDemand : Routine 40 := mapRegisters massRoles demandPreserved
theorem massChild_executes (source weights query saved : List Bool)
    (accepted : Bool) (tail : List Bool) (nodes : List Executable.Node)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) :
    ∃ time ≤ 15000*(source.length+weights.length+total.size+target.size+(old+1).size+1)^5,
      Executes massChild (massFile source weights target.bits (old+1).bits query (accepted::tail) total.bits [] saved) time (massFile source weights target.bits (old+1).bits query (accepted::tail) (total+childRangeSum nodes target old 0 values).bits [] saved) := by
  let original := massFile source weights target.bits (old+1).bits query (accepted::tail) total.bits [] saved
  let localStore : Store 34 := original ∘ massRoles
  have work (r : Fin 36) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,original,massFile,massRoles]
  obtain ⟨time,bound,run⟩ := childPreserved_executes localStore accepted tail
    (by simp [localStore,original,massFile,massRoles]) work
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    nodes values length nodeSuffix weightSuffix
    (by simpa [localStore,original,massFile,massRoles] using nodeInput)
    (by simpa [localStore,original,massFile,massRoles] using weightInput)
    target old total
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
  refine ⟨time,by simpa [localStore,original,massFile,massRoles] using bound,?_⟩
  apply relocate_executes_frame childPreserved massRoles original _ localStore _ time rfl _ _ run
  · intro r
    fin_cases r <;> simp [original,localStore,massFile,massRoles]
  · intro r outside
    have different : r≠21 := by intro same;subst r;exact outside 21 rfl
    simp [original,massFile,different]
theorem massSupply_executes (source weights query child saved : List Bool)
    (accepted : Bool) (tail : List Bool) (nodes : List Executable.Node)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) :
    ∃ time ≤ 1800000*(source.length+weights.length+total.size+target.size+(old+1).size+1)^9,
      Executes massSupply (massFile source weights target.bits (old+1).bits query (accepted::tail) child total.bits saved) time (massFile source weights target.bits (old+1).bits query (accepted::tail) child (total+supplyRangeSum nodes target old 0 values).bits saved) := by
  let original := massFile source weights target.bits (old+1).bits query (accepted::tail) child total.bits saved
  let localStore : Store 34 := original ∘ massRoles
  have work (r : Fin 36) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,original,massFile,massRoles]
  obtain ⟨time,bound,run⟩ := supplyPreserved_executes localStore accepted tail
    (by simp [localStore,original,massFile,massRoles]) work
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    nodes values length nodeSuffix weightSuffix
    (by simpa [localStore,original,massFile,massRoles] using nodeInput)
    (by simpa [localStore,original,massFile,massRoles] using weightInput)
    target old total
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
  refine ⟨time,by simpa [localStore,original,massFile,massRoles] using bound,?_⟩
  apply relocate_executes_frame supplyPreserved massRoles original _ localStore _ time rfl _ _ run
  · intro r
    fin_cases r <;> simp [original,localStore,massFile,massRoles]
  · intro r outside
    have different : r≠26 := by intro same;subst r;exact outside 26 rfl
    simp [original,massFile,different]
theorem massDemand_executes (source weights query child saved : List Bool)
    (accepted : Bool) (tail : List Bool) (nodes : List Executable.Node)
    (sorted : ∀node∈nodes, Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) :
    ∃ time ≤ 94000000*(source.length+weights.length+total.size+target.size+old.size+1)^15,
      Executes massDemand (massFile source weights target.bits old.bits query (accepted::tail) child total.bits saved) time (massFile source weights target.bits old.bits query (accepted::tail) child (total+demandRangeSum nodes target old 0 values).bits saved) := by
  let original := massFile source weights target.bits old.bits query (accepted::tail) child total.bits saved
  let localStore : Store 34 := original ∘ massRoles
  have work (r : Fin 36) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,original,massFile,massRoles]
  obtain ⟨time,bound,run⟩ := demandPreserved_executes localStore accepted tail
    (by simp [localStore,original,massFile,massRoles]) work
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    nodes sorted values length nodeSuffix weightSuffix
    (by simpa [localStore,original,massFile,massRoles] using nodeInput)
    (by simpa [localStore,original,massFile,massRoles] using weightInput)
    target old total
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
    (by simp [localStore,original,massFile,massRoles])
  refine ⟨time,by simpa [localStore,original,massFile,massRoles] using bound,?_⟩
  apply relocate_executes_frame demandPreserved massRoles original _ localStore _ time rfl _ _ run
  · intro r
    fin_cases r <;> simp [original,localStore,massFile,massRoles]
  · intro r outside
    have different : r≠26 := by intro same;subst r;exact outside 26 rfl
    simp [original,massFile,different]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def massPrepare : Routine 40 := sequence (ofProgram (ListPrograms.copyProgram 39 36 25 33))
  (DagValidation.incrementRoutine 39 0 25 2)
theorem massPrepare_executes (source weights level status child accumulator saved : List Bool)
    (query : Nat) :
    ∃ time ≤ 10*(query.size+1),
      Executes massPrepare (massFile source weights level [] query.bits status child accumulator saved) time
        (massFile source weights level (query+1).bits query.bits status child accumulator saved) := by
  let original := massFile source weights level [] query.bits status child accumulator saved
  have copying := copy_executes 39 36 25 33 (by decide) (by decide) (by decide) original
    (by simp [original,massFile])
  have queryAt : original 36=query.bits := by simp [original,massFile]
  have parentAt : original 25=[] := by simp [original,massFile]
  rw [queryAt,parentAt,List.append_nil,Encoding.bits_length] at copying
  let copied := Function.update original 25 query.bits
  obtain ⟨time,bound,incrementing⟩ := DagValidation.increment_natural 39 0 25 2
    (by decide) (by decide) (by decide) copied (by simp [copied,original,massFile])
    (by simp [copied,original,massFile]) query (by simp [copied])
  have final : Function.update copied 25 (query+1).bits=
      massFile source weights level (query+1).bits query.bits status child accumulator saved := by
    funext r
    fin_cases r <;> simp [copied,original,massFile]
  rw [final] at incrementing
  have execution := copying.sequence incrementing
  exact ⟨_,by omega,execution⟩
def massKeepSupply : Routine 40 := sequence (ofProgram (ListPrograms.copyProgram 39 26 37 33))
  (sequence (clear 26) (sequence (clear 25) (ofProgram (ListPrograms.copyProgram 39 36 25 33))))
theorem massKeepSupply_executes (source weights level status child : List Bool) (query supplied : Nat) :
    ∃ time ≤ 10*(query.size+supplied.size+1),
      Executes massKeepSupply
        (massFile source weights level (query+1).bits query.bits status child supplied.bits []) time
        (massFile source weights level query.bits query.bits status child [] supplied.bits) := by
  let original := massFile source weights level (query+1).bits query.bits status child supplied.bits []
  have copying := copy_executes 39 26 37 33 (by decide) (by decide) (by decide) original
    (by simp [original,massFile])
  have at26 : original 26=supplied.bits := by simp [original,massFile]
  have at37 : original 37=[] := by simp [original,massFile]
  rw [at26,at37,List.append_nil,Encoding.bits_length] at copying
  let copied := Function.update original 37 supplied.bits
  have clearAccumulator := clear_executes (26:Fin 42) copied
  have copied26 : copied 26=supplied.bits := by simp [copied,at26]
  rw [copied26,Encoding.bits_length] at clearAccumulator
  let noAccumulator := Function.update copied 26 []
  have clearParent := clear_executes (25:Fin 42) noAccumulator
  have no25 : noAccumulator 25=(query+1).bits := by simp [noAccumulator,copied,original,massFile]
  rw [no25,Encoding.bits_length] at clearParent
  let cleared := Function.update noAccumulator 25 []
  have parentCopy := copy_executes 39 36 25 33 (by decide) (by decide) (by decide) cleared
    (by simp [cleared,noAccumulator,copied,original,massFile])
  have clear36 : cleared 36=query.bits := by simp [cleared,noAccumulator,copied,original,massFile]
  have clear25 : cleared 25=[] := by simp [cleared]
  rw [clear36,clear25,List.append_nil,Encoding.bits_length] at parentCopy
  have final : Function.update cleared 25 query.bits=
      massFile source weights level query.bits query.bits status child [] supplied.bits := by
    funext r
    fin_cases r <;> simp [cleared,noAccumulator,copied,original,massFile]
  rw [final] at parentCopy
  have nextBits : (query+1).size ≤ query.size+1 := by
    have bound := DagValidation.increment_length_le query.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using bound
  have execution := copying.sequence (clearAccumulator.sequence (clearParent.sequence parentCopy))
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def massCalculate : Routine 40 := sequence massPrepare
  (sequence massChild (sequence massSupply
    (sequence massKeepSupply (sequence massDemand (clear 25)))))
theorem massCalculate_executes (source weights : List Bool) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old : Nat) :
    ∃ time ≤ 100000000*(source.length+weights.length+target.size+old.size+2)^15,
      Executes massCalculate (massFile source weights target.bits [] old.bits (accepted::tail) [] [] []) time
        (massFile source weights target.bits [] old.bits (accepted::tail)
          (childRangeSum nodes target old 0 values).bits
          (demandRangeSum nodes target old 0 values).bits
          (supplyRangeSum nodes target old 0 values).bits) := by
  let children := childRangeSum nodes target old 0 values
  let supplied := supplyRangeSum nodes target old 0 values
  let demanded := demandRangeSum nodes target old 0 values
  obtain ⟨prepareTime,prepareBound,preparing⟩ := massPrepare_executes source weights target.bits
    (accepted::tail) [] [] [] old
  obtain ⟨childTime,childBound,childRun⟩ := massChild_executes source weights old.bits [] accepted tail
    nodes values length nodeSuffix weightSuffix nodeInput weightInput target old 0
  obtain ⟨supplyTime,supplyBound,supplyRun⟩ := massSupply_executes source weights old.bits children.bits []
    accepted tail nodes values length nodeSuffix weightSuffix nodeInput weightInput target old 0
  obtain ⟨keepTime,keepBound,keeping⟩ := massKeepSupply_executes source weights target.bits
    (accepted::tail) children.bits old supplied
  obtain ⟨demandTime,demandBound,demandRun⟩ := massDemand_executes source weights old.bits children.bits supplied.bits
    accepted tail nodes sorted values length nodeSuffix weightSuffix nodeInput weightInput target old 0
  simp only [Nat.zero_bits,Nat.size_zero,Nat.zero_add,Nat.add_zero] at childBound childRun supplyBound supplyRun demandBound demandRun
  let ready := massFile source weights target.bits old.bits old.bits (accepted::tail)
    children.bits demanded.bits supplied.bits
  have clearing := clear_executes (25:Fin 42) ready
  have oldAt : ready 25=old.bits := by simp [ready,massFile]
  rw [oldAt,Encoding.bits_length] at clearing
  have final : Function.update ready 25 []=
      massFile source weights target.bits [] old.bits (accepted::tail) children.bits demanded.bits supplied.bits := by
    funext r
    fin_cases r <;> simp [ready,massFile]
  rw [final] at clearing
  have successorSize : (old+1).size ≤ old.size+1 := by
    have bound := DagValidation.increment_length_le old.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using bound
  let S := source.length+weights.length+target.size+old.size+2
  have positive : 1 ≤ S := by dsimp only [S];omega
  have base : source.length+weights.length+target.size+(old+1).size+1 ≤ S := by dsimp only [S];omega
  have simpleBase : source.length+weights.length+target.size+old.size+1 ≤ S := by dsimp only [S];omega
  have childLimit : childTime ≤ 15000*S^15 := childBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left base 5).trans (Nat.pow_le_pow_right positive (by decide))))
  have supplyLimit : supplyTime ≤ 1800000*S^15 := supplyBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left base 9).trans (Nat.pow_le_pow_right positive (by decide))))
  have demandLimit : demandTime ≤ 94000000*S^15 := demandBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left simpleBase 15))
  have nodeSequence : (Encoding.sequence Encoding.node nodes).length ≤ source.length := by
    rw [nodeInput]
    change _ ≤ ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append]
    omega
  have nodeBound (node : Executable.Node) (member : node∈nodes) : (Encoding.node.encode node).length ≤ source.length :=
    (DagValidation.node_sequence_member_le nodes node member).trans nodeSequence
  have count := (DagValidation.node_sequence_count_le nodes).trans nodeSequence
  have weightSequence : (Encoding.sequence Encoding.natural values).length ≤ weights.length := by
    rw [weightInput]
    change _ ≤ ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++weightSuffix).length
    simp only [List.length_append]
    omega
  have suppliedBits := supplyRangeSum_size nodes target old 0 0 values (by omega) source.length nodeBound
  simp only [Nat.zero_add,Nat.size_zero] at suppliedBits
  have sourceS : source.length ≤ S := by dsimp only [S];omega
  have weightsS : weights.length ≤ S := by dsimp only [S];omega
  have valuesS : values.length ≤ S := by omega
  have suppliedLimit : supplied.size ≤ S+S^2 := by
    have product := Nat.mul_le_mul valuesS sourceS
    rw [←pow_two] at product
    dsimp only [supplied]
    omega
  have oldLimit : old.size ≤ S := by dsimp only [S];omega
  have linear : S ≤ S^15 := Nat.le_self_pow (by decide) _
  have square : S^2 ≤ S^15 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  have execution := preparing.sequence (childRun.sequence (supplyRun.sequence
    (keeping.sequence (demandRun.sequence clearing))))
  exact ⟨_,by change _ ≤ 100000000*S^15;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
theorem mass_sorted_of_valid (vista : Executable.Vista) (valid : vista.valid=true)
    (index : Nat) (inside : index<vista.nodes.size) :
    Executable.countsSorted (vista.node index).incoming=true := by
  have checked := Executable.nodeValid_of_valid vista valid index inside
  by_cases zero : (vista.node index).level=0
  · have empty := (Executable.nodeValid_zero vista index checked zero).2.2
    simp [empty,Executable.countsSorted]
  · obtain ⟨_,_,_,_,_,sorted,_⟩ := Executable.nodeValid_positive vista index checked zero
    exact sorted
theorem massCalculate_actual (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (source weightWord : List Bool) (accepted : Bool) (tail nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode vista.nodes.toList++nodeSuffix)
    (weightInput : weightWord=(Encoding.list Encoding.natural).encode weights.toList++weightSuffix)
    (round old : Nat) :
    ∃ time ≤ 100000000*(source.length+weightWord.length+(round+1).size+old.size+2)^15,
      Executes massCalculate
        (massFile source weightWord (round+1).bits [] old.bits (accepted::tail) [] [] []) time
        (massFile source weightWord (round+1).bits [] old.bits (accepted::tail)
          (RealizabilityVerifier.childCount vista weights round old).bits
          (RealizabilityVerifier.demand vista weights round old).bits
          (RealizabilityVerifier.supply vista weights round old).bits) := by
  have sortedAt := mass_sorted_of_valid vista valid
  have sorted (node : Executable.Node) (member : node∈vista.nodes.toList) :
      Executable.countsSorted node.incoming=true := by
    obtain ⟨index,inside,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
    simpa [Executable.Vista.node,inside] using sortedAt index inside
  simpa only [childRangeSum_vista vista weights round old length,
    supplyRangeSum_vista vista weights round old length,
    demandRangeSum_vista vista weights round old length sortedAt] using
    massCalculate_executes source weightWord accepted tail vista.nodes.toList sorted weights.toList
      (by simpa only [Array.length_toList] using length) nodeSuffix weightSuffix
      nodeInput weightInput (round+1) old
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem childRangeSum_size (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) :
    (total+childRangeSum nodes target old start values).size ≤
      total.size+(Encoding.sequence Encoding.natural values).length := by
  induction values generalizing start total with
  | nil => simp [childRangeSum,Encoding.sequence]
  | cons value values ih =>
    let node := nodes[start]?.getD default
    let nextTotal := total+childContribution node target old value
    have nextSize := child_total_size node target old total value
    have tailBound := ih (start+1) nextTotal
    simp only [childRangeSum,←Nat.add_assoc]
    change (nextTotal+childRangeSum nodes target old (start+1) values).size ≤ _
    simp only [Encoding.sequence,List.length_append,Encoding.natural_length]
    dsimp only [nextTotal] at tailBound ⊢
    omega
def massInputSize (nodes : List Executable.Node) (values : List Nat) : Nat :=
  ((Encoding.list Encoding.node).encode nodes).length+
  ((Encoding.list Encoding.natural).encode values).length+1
theorem massInputSize_positive (nodes : List Executable.Node) (values : List Nat) :
    1 ≤ massInputSize nodes values := by unfold massInputSize;omega
theorem naturalPayload_size_le_sequence (values : List Nat) (index : Nat) :
    (values[index]?.getD 0).size ≤ (Encoding.sequence Encoding.natural values).length := by
  induction values generalizing index with
  | nil => simp [Encoding.sequence]
  | cons value values ih =>
    cases index with
    | zero => simp [Encoding.sequence,Encoding.natural_length];omega
    | succ index =>
      have tail := ih index
      simp only [List.getElem?_cons_succ,Encoding.sequence,List.length_append,Encoding.natural_length]
      omega
theorem massRangeSums_size (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true) (target old : Nat) :
    (childRangeSum nodes target old 0 values).size ≤ 2*(massInputSize nodes values)^2 ∧
    (supplyRangeSum nodes target old 0 values).size ≤ 2*(massInputSize nodes values)^2 ∧
    (demandRangeSum nodes target old 0 values).size ≤ 2*(massInputSize nodes values)^2 := by
  let S := massInputSize nodes values
  let B := ((Encoding.list Encoding.node).encode nodes).length
  have nodeSequence : (Encoding.sequence Encoding.node nodes).length ≤ B := by
    change _ ≤ (Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes).length
    simp only [List.length_append]
    omega
  have bounded (node : Executable.Node) (member : node∈nodes) : (Encoding.node.encode node).length ≤ B :=
    (DagValidation.node_sequence_member_le nodes node member).trans nodeSequence
  have weightSequence : (Encoding.sequence Encoding.natural values).length ≤ S := by
    change _ ≤ ((Encoding.list Encoding.node).encode nodes).length+
      (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length+1
    simp only [List.length_append]
    omega
  have count : values.length ≤ S := by
    have number := (DagValidation.node_sequence_count_le nodes).trans nodeSequence
    dsimp only [S,massInputSize,B] at *
    omega
  have boundS : B ≤ S := by dsimp only [B,S,massInputSize];omega
  have child := childRangeSum_size nodes target old 0 0 values
  have supply := supplyRangeSum_size nodes target old 0 0 values (by omega) B bounded
  have demand := demandRangeSum_size nodes target old 0 0 values (by omega) B bounded sorted
  simp only [Nat.zero_add,Nat.size_zero] at child supply demand
  have product : values.length*B ≤ S^2 := by simpa only [pow_two] using Nat.mul_le_mul count boundS
  have linear : S ≤ S^2 := Nat.le_self_pow (by decide) _
  change _ ≤ 2*S^2 ∧ _ ≤ 2*S^2 ∧ _ ≤ 2*S^2
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def balanceFile (source weights level query status answer : List Bool) : Store 40 :=
  Function.update (massFile source weights level [] query status [] [] []) 0 answer
abbrev checkAt : Routine 40 := sequence massCalculate
  (sequence (ofProgram (Compare.equalityProgram 40 26 37 0)) (clear 21))
theorem checkAt_executes (source weights : List Bool) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (sorted : ∀ node∈nodes,Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old : Nat) :
    ∃ time ≤ 100000100*(source.length+weights.length+target.size+old.size+2)^15,
      Executes checkAt (massFile source weights target.bits [] old.bits (accepted::tail) [] [] []) time
        (balanceFile source weights target.bits old.bits (accepted::tail)
          [decide (demandRangeSum nodes target old 0 values=supplyRangeSum nodes target old 0 values)]) := by
  obtain ⟨massTime,massBound,a⟩ := massCalculate_executes source weights accepted tail nodes sorted values
    length nodeSuffix weightSuffix nodeInput weightInput target old
  let child := childRangeSum nodes target old 0 values
  let demand := demandRangeSum nodes target old 0 values
  let supply := supplyRangeSum nodes target old 0 values
  let computed := massFile source weights target.bits [] old.bits (accepted::tail) child.bits demand.bits supply.bits
  have b := Compare.equality_executes 40 (26:Fin 42) 37 0 (by decide) (by decide) (by decide) computed
  have demandAt : computed 26=demand.bits := by simp [computed,massFile]
  have supplyAt : computed 37=supply.bits := by simp [computed,massFile]
  have outputAt : computed 0=[] := by simp [computed,massFile]
  have injective : demand.bits=supply.bits ↔ demand=supply := by
    constructor
    · intro equal
      have values := congrArg Encoding.value equal
      simpa only [Encoding.value_bits] using values
    · exact congrArg Nat.bits
  rw [demandAt,supplyAt,outputAt] at b
  simp only [injective] at b
  let compared := Function.update
    (massFile source weights target.bits [] old.bits (accepted::tail) child.bits [] []) 0 [decide (demand=supply)]
  have bResult : Function.update (Function.update (Function.update computed 26 []) 37 []) 0
      [decide (demand=supply)]=compared := by
    funext r
    fin_cases r <;> simp [computed,massFile,compared]
  rw [bResult] at b
  have c := clear_executes (21:Fin 42) compared
  have childAt : compared 21=child.bits := by simp [compared,massFile]
  rw [childAt,Encoding.bits_length] at c
  have cResult : Function.update compared 21 []=
      balanceFile source weights target.bits old.bits (accepted::tail) [decide (demand=supply)] := by
    funext r
    fin_cases r <;> simp [compared,massFile,balanceFile]
  rw [cResult] at c
  have comparison := Compare.equalityCost_le demand.bits supply.bits
  simp only [Encoding.bits_length] at comparison
  have masses := massRangeSums_size nodes values length sorted target old
  have inputBound : massInputSize nodes values ≤ source.length+weights.length+target.size+old.size+2 := by
    simp only [massInputSize,nodeInput,weightInput,List.length_append]
    omega
  let S := source.length+weights.length+target.size+old.size+2
  have raised := Nat.pow_le_pow_left inputBound 2
  have sizes : child.size+supply.size+demand.size ≤ 6*S^2 := by
    dsimp only [child,supply,demand]
    change (massInputSize nodes values)^2 ≤ S^2 at raised
    omega
  have positive : 1 ≤ S := by dsimp only [S];omega
  have square : S^2 ≤ S^15 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change massTime ≤ 100000000*S^15 at massBound
  change _ ≤ 100000100*S^15
  omega
theorem checkAt_actual (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round old : Nat) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 100000100*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+(round+1).size+old.size+2)^15,
      Executes checkAt
        (massFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] old.bits (accepted::tail) [] [] []) time
        (balanceFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits old.bits (accepted::tail)
          [decide (RealizabilityVerifier.demand vista weights round old=
            RealizabilityVerifier.supply vista weights round old)]) := by
  have sortedAt := mass_sorted_of_valid vista valid
  have sorted (node : Executable.Node) (member : node∈vista.nodes.toList) :
      Executable.countsSorted node.incoming=true := by
    obtain ⟨index,inside,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
    simpa [Executable.Vista.node,inside] using sortedAt index inside
  simpa only [demandRangeSum_vista vista weights round old length sortedAt,
    supplyRangeSum_vista vista weights round old length] using
    checkAt_executes (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
      accepted tail vista.nodes.toList sorted weights.toList
      (by simpa only [Array.length_toList] using length) (Encoding.natural.encode vista.bottom) []
      rfl (by simp [Encoding.array,Encoding.transport,Encoding.list]) (round+1) old
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev guardAt : Routine 40 := sequence checkAt
  (sequence (move 39 0 1 41) (ofProgram (combineFlagsProgram 40 1)))
theorem guardAt_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round old : Nat) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 100000200*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+(round+1).size+old.size+2)^15,
      Executes guardAt
        (massFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] old.bits (accepted::tail) [] [] []) time
        (massFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] old.bits
          ((accepted && Executable.auditBalanceAt vista weights round old)::tail) [] [] []) := by
  let source := Encoding.vista.encode vista
  let encoded := (Encoding.array Encoding.natural).encode weights
  let answer := Executable.auditBalanceAt vista weights round old
  obtain ⟨time,bounded,a⟩ := checkAt_actual vista weights valid length round old accepted tail
  let checked := balanceFile source encoded (round+1).bits old.bits (accepted::tail) [answer]
  have b := move_executes 39 (0:Fin 42) 1 41 (by decide) (by decide) (by decide) checked
    (by simp [checked,balanceFile,massFile])
  have sourceAt : checked 0=[answer] := by simp [checked,balanceFile]
  have statusAt : checked 1=accepted::tail := by simp [checked,balanceFile,massFile]
  rw [sourceAt,statusAt] at b
  let combined := massFile source encoded (round+1).bits [] old.bits
    (answer::accepted::tail) [] [] []
  have bResult : Function.update (Function.update checked 1 ([answer]++accepted::tail)) 0 []=combined := by
    funext r
    fin_cases r <;> simp [checked,balanceFile,massFile,combined]
  rw [bResult] at b
  have c := combineFlags_executes 40 (1:Fin 42) combined accepted answer tail (by simp [combined,massFile])
  have cResult : Function.update combined 1 ((accepted && answer)::tail)=
      massFile source encoded (round+1).bits [] old.bits ((accepted && answer)::tail) [] [] [] := by
    funext r
    fin_cases r <;> simp [combined,massFile]
  rw [cResult] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have positive : 1 ≤ ((Encoding.vista.encode vista).length+
      ((Encoding.array Encoding.natural).encode weights).length+(round+1).size+old.size+2)^15 :=
    Nat.one_le_pow _ _ (by omega)
  simp only [List.length_cons,List.length_nil]
  omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def bankFile (source weights target query status : List Bool) (saved : Fin 8 → List Bool) : Store 48 :=
  fun r=>if h:r.val<42 then massFile source weights target [] query status [] [] [] ⟨r.val,h⟩
    else saved ⟨r.val-42,by omega⟩
def massRoles : Fin 42 ↪ Fin 50 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 50=>r.val) equal)⟩
abbrev bankGuard : Routine 48 := relocate guardAt massRoles
theorem bankGuard_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round old : Nat) (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool) :
    ∃ time ≤ 100000200*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+(round+1).size+old.size+2)^15,
      Executes bankGuard
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits old.bits (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits old.bits
          ((accepted && Executable.auditBalanceAt vista weights round old)::tail) saved) := by
  obtain ⟨time,bounded,executed⟩ := guardAt_executes vista weights valid length round old accepted tail
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame guardAt massRoles _ _ _ _ time _ _ _ executed
  · funext r
    simp [bankFile,massRoles,r.isLt]
  · intro r
    simp [bankFile,massRoles,r.isLt]
  · intro r outside
    have beyond : ¬r.val<42 := by
      intro inside
      exact outside ⟨r.val,inside⟩ (by apply Fin.ext;rfl)
    simp [bankFile,beyond]
abbrev prepareQuery : Routine 48 := sequence (ofProgram (ListPrograms.copyProgram 47 43 26 4))
  (ofProgram (Unary.toBinaryProgram 47 26 36 4))
theorem prepareQuery_executes (store : Store 48) (index : Nat)
    (counter : store 43=List.replicate index true) (e4 : store 4=[]) (e26 : store 26=[]) (e36 : store 36=[]) :
    ∃ time ≤ 20*(index+1)^2,
      Executes prepareQuery store time (Function.update store 36 index.bits) := by
  have a := copy_executes 47 (43:Fin 50) 26 4 (by decide) (by decide) (by decide) store e4
  rw [counter,e26,List.append_nil,List.length_replicate] at a
  let copied := Function.update store 26 (List.replicate index true)
  obtain ⟨time,bounded,b⟩ := toBinary_executes 47 (26:Fin 50) 36 4 (by decide) (by decide) (by decide)
    copied 0 (by simp [copied,e36]) (by simp [copied,e4])
  have source : copied 26=List.replicate index true := by simp [copied]
  rw [source,List.length_replicate,Nat.zero_add] at b bounded
  have restored : Function.update (Function.update copied 26 []) 36 index.bits=Function.update store 36 index.bits := by
    simp only [copied,Function.update_idem]
    rw [←e26,Function.update_eq_self]
  rw [restored] at b
  refine ⟨_,?_,a.sequence b⟩
  nlinarith
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
abbrev checkCurrent : Routine 48 := sequence prepareQuery (sequence bankGuard (clear 36))
theorem checkCurrent_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round index : Nat) (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (counter : saved 1=List.replicate index true) :
    ∃ time ≤ 100001000*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+(round+1).size+index+2)^15,
      Executes checkCurrent
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && Executable.auditBalanceAt vista weights round index)::tail) saved) := by
  let source := Encoding.vista.encode vista
  let encoded := (Encoding.array Encoding.natural).encode weights
  let store := bankFile source encoded (round+1).bits [] (accepted::tail) saved
  obtain ⟨prepareTime,prepareBound,a⟩ := prepareQuery_executes store index
    (by simpa [store,bankFile] using counter)
    (by simp [store,bankFile,massFile])
    (by simp [store,bankFile,massFile])
    (by simp [store,bankFile,massFile])
  have prepared : Function.update store 36 index.bits=
      bankFile source encoded (round+1).bits index.bits (accepted::tail) saved := by
    funext r
    fin_cases r <;> simp [store,bankFile,massFile]
  rw [prepared] at a
  obtain ⟨bodyTime,bodyBound,b⟩ := bankGuard_executes vista weights valid length round index accepted tail saved
  let checked := bankFile source encoded (round+1).bits index.bits
    ((accepted && Executable.auditBalanceAt vista weights round index)::tail) saved
  have c := clear_executes (36:Fin 50) checked
  have query : checked 36=index.bits := by simp [checked,bankFile,massFile]
  rw [query,Encoding.bits_length] at c
  have result : Function.update checked 36 []=
      bankFile source encoded (round+1).bits []
        ((accepted && Executable.auditBalanceAt vista weights round index)::tail) saved := by
    funext r
    fin_cases r <;> simp [checked,bankFile,massFile]
  rw [result] at c
  let S := source.length+encoded.length+(round+1).size+index+2
  have bits : index.size ≤ index := Nat.size_le.mpr Nat.lt_two_pow_self
  have bodyBase : source.length+encoded.length+(round+1).size+index.size+2 ≤ S := by dsimp only [S];omega
  have bodyLimit := bodyBound.trans (Nat.mul_le_mul_left 100000200 (Nat.pow_le_pow_left bodyBase 15))
  have positive : 1 ≤ S := by dsimp only [S];omega
  have square : (index+1)^2 ≤ S^15 :=
    (Nat.pow_le_pow_left (by dsimp only [S];omega : index+1 ≤ S) 2).trans
      (Nat.pow_le_pow_right positive (by decide))
  have linear : S ≤ S^15 := Nat.le_self_pow (by decide) _
  have indexSize : index ≤ S := by dsimp only [S];omega
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change _ ≤ 100001000*S^15
  omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def selectRoles : Fin 32 ↪ Fin 50 :=
  ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,42,43,19,20,21,22,23,24,25,26,27,28,29,44,45],by decide⟩
abbrev selectCurrent : Routine 48 := relocate AuditPropagation.selectedLevel selectRoles
theorem selectCurrent_executes (vista : Executable.Vista) (weights : Array Nat)
    (round index : Nat) (inside : index<vista.nodes.size)
    (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (counter : saved 1=List.replicate index true) (query : saved 2=round.bits) (flag : saved 3=[]) :
    ∃ time ≤ 8000*((saved 0).length+round.size+1)^4,
      Executes selectCurrent
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (Function.update
          (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
            (round+1).bits [] (accepted::tail) saved) 45 [decide ((vista.node index).level=round)]) := by
  let store := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
    (round+1).bits [] (accepted::tail) saved
  let localStore : Store 30 := store ∘ selectRoles
  have work (r : Fin 32) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    fin_cases r <;> simp_all [localStore,store,bankFile,massFile,selectRoles]
  let index' : Fin vista.nodes.toList.length := ⟨index,by simpa using inside⟩
  obtain ⟨time,bounded,executed⟩ := AuditPropagation.selectedLevel_executes localStore accepted tail
    (by simp [localStore,store,bankFile,massFile,selectRoles]) work
    (by simp [localStore,store,bankFile,massFile,selectRoles]) vista.nodes.toList index'
    (Encoding.natural.encode vista.bottom)
    (by simpa [localStore,store,bankFile,selectRoles] using table)
    (by simp [localStore,store,bankFile,selectRoles,counter,index']) round
    (by simpa [localStore,store,bankFile,selectRoles] using query)
  have selected : vista.nodes.toList[index']=vista.node index := by
    simp [index',Executable.Vista.node,inside]
  have vacant : localStore 31=[] := by simp [localStore,store,bankFile,selectRoles,flag]
  rw [selected,vacant] at executed
  refine ⟨time,by simpa [localStore,store,bankFile,selectRoles] using bounded,?_⟩
  apply relocate_executes_frame AuditPropagation.selectedLevel selectRoles store _ localStore _ time rfl _ _ executed
  · intro r
    fin_cases r <;> simp [localStore,selectRoles,store]
  · intro r outside
    have different : r≠45 := by intro equal;subst r;exact outside 31 rfl
    simp [different,store]
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
abbrev chooseCurrent : Routine 48 := sequence selectCurrent (branchRoutine 45 checkCurrent (skip 48))
def selectedCheck (vista : Executable.Vista) (weights : Array Nat) (round index : Nat) : Bool :=
  if (vista.node index).level=round then Executable.auditBalanceAt vista weights round index else true
theorem chooseCurrent_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round index : Nat) (inside : index<vista.nodes.size)
    (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (counter : saved 1=List.replicate index true) (query : saved 2=round.bits) (flag : saved 3=[]) :
    ∃ time ≤ 100020000*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+round.size+(round+1).size+index+2)^15,
      Executes chooseCurrent
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && selectedCheck vista weights round index)::tail) saved) := by
  let source := Encoding.vista.encode vista
  let encoded := (Encoding.array Encoding.natural).encode weights
  let store := bankFile source encoded (round+1).bits [] (accepted::tail) saved
  obtain ⟨selectTime,selectBound,a⟩ := selectCurrent_executes vista weights round index inside accepted tail
    saved table counter query flag
  let decided := Function.update store 45 [decide ((vista.node index).level=round)]
  have flagEmpty : store 45=[] := by simp [store,bankFile,flag]
  have restored : Function.update decided 45 []=store := by
    simp only [decided,Function.update_idem]
    rw [←flagEmpty,Function.update_eq_self]
  let S := source.length+encoded.length+round.size+(round+1).size+index+2
  have positive : 1 ≤ S := by dsimp only [S];omega
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  have tableBound : (saved 0).length ≤ source.length := by
    rw [table]
    change _ ≤ (Encoding.natural.encode vista.nodes.size++
      Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length
    simp only [List.length_append]
    omega
  have selectionLimit : selectTime ≤ 8000*S^15 := selectBound.trans
    (Nat.mul_le_mul_left 8000 ((Nat.pow_le_pow_left (by dsimp only [S];omega) 4).trans
      (Nat.pow_le_pow_right positive (by decide))))
  by_cases selected : (vista.node index).level=round
  · obtain ⟨bodyTime,bodyBound,b⟩ := checkCurrent_executes vista weights valid length round index accepted tail saved counter
    have branch := branch_executes_true (45:Fin 50) checkCurrent (skip 48) decided _ [] bodyTime
      (by simp [decided,selected]) (by rw [restored];exact b)
    have combined := a.sequence branch
    simp only [selectedCheck,if_pos selected]
    refine ⟨_,?_,combined⟩
    have bodyLimit : bodyTime ≤ 100001000*S^15 := bodyBound.trans
      (Nat.mul_le_mul_left 100001000 (Nat.pow_le_pow_left (by dsimp only [S,source,encoded];omega) 15))
    change _ ≤ 100020000*S^15
    omega
  · have branch := branch_executes_false (45:Fin 50) checkCurrent (skip 48) decided store [] 0
      (by simp [decided,selected]) (by rw [restored];exact skip_executes store)
    have combined := a.sequence branch
    simp only [selectedCheck,if_neg selected,Bool.and_true]
    refine ⟨_,?_,combined⟩
    change _ ≤ 100020000*S^15
    omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev balanceItem : Routine 48 := sequence chooseCurrent (pushBit 43 true)
theorem bankFile_saved_update (source weights target query status : List Bool)
    (saved : Fin 8 → List Bool) (index : Fin 8) (word : List Bool) :
    Function.update (bankFile source weights target query status saved)
      ⟨index.val+42,by omega⟩ word=
      bankFile source weights target query status (Function.update saved index word) := by
  funext r
  by_cases inside : r.val<42
  · have different : r≠(⟨index.val+42,by omega⟩ : Fin 50) := by
      intro equal
      have value := congrArg Fin.val equal
      change r.val=index.val+42 at value
      omega
    simp [bankFile,inside,different]
  · by_cases same : r.val=index.val+42
    · have equal : r=(⟨index.val+42,by omega⟩ : Fin 50) := Fin.ext same
      have lower : (⟨r.val-42,by omega⟩ : Fin 8)=index := by
        apply Fin.ext
        change r.val-42=index.val
        omega
      calc
        _=word := by simp [Function.update,equal]
        _=_ := by simp [bankFile,inside,lower]
    · have different : r≠(⟨index.val+42,by omega⟩ : Fin 50) := by
        intro equal
        have value := congrArg Fin.val equal
        change r.val=index.val+42 at value
        exact same value
      have lower : (⟨r.val-42,by omega⟩ : Fin 8)≠index := by
        intro equal
        have value := congrArg Fin.val equal
        change r.val-42=index.val at value
        omega
      simp [bankFile,inside,different,lower]
theorem balanceItem_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round index : Nat) (inside : index<vista.nodes.size)
    (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (counter : saved 1=List.replicate index true) (query : saved 2=round.bits) (flag : saved 3=[]) :
    ∃ time ≤ 100020100*((Encoding.vista.encode vista).length+
        ((Encoding.array Encoding.natural).encode weights).length+round.size+(round+1).size+index+2)^15,
      Executes balanceItem
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && selectedCheck vista weights round index)::tail)
          (Function.update saved 1 (List.replicate (index+1) true))) := by
  obtain ⟨time,bounded,a⟩ := chooseCurrent_executes vista weights valid length round index inside accepted tail saved table counter query flag
  let checked := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
    (round+1).bits [] ((accepted && selectedCheck vista weights round index)::tail) saved
  have b := pushBit_executes (43:Fin 50) true checked
  have source : checked 43=List.replicate index true := by simpa [checked,bankFile] using counter
  rw [source,←List.replicate_succ] at b
  have result : Function.update checked 43 (List.replicate (index+1) true)=
      bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
        (round+1).bits [] ((accepted && selectedCheck vista weights round index)::tail)
        (Function.update saved 1 (List.replicate (index+1) true)) :=
    bankFile_saved_update _ _ _ _ _ saved 1 _
  rw [result] at b
  refine ⟨_,?_,a.sequence b⟩
  have one : 1 ≤ ((Encoding.vista.encode vista).length+
      ((Encoding.array Encoding.natural).encode weights).length+round.size+(round+1).size+index+2)^15 :=
    Nat.one_le_pow _ _ (by omega)
  omega
end Counting.StackMachine.AuditBalance
end
section
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
def rangeCheck (vista : Executable.Vista) (weights : Array Nat) (round : Nat) : Nat → Nat → Bool
  | _,0=>true
  | start,count+1=>selectedCheck vista weights round start && rangeCheck vista weights round (start+1) count
abbrev levelLoop : Routine 48 := forEach 46 balanceItem
def loopSaved (saved : Fin 8 → List Bool) (start count : Nat) : Fin 8 → List Bool :=
  Function.update (Function.update saved 1 (List.replicate (start+count) true)) 4 []
def levelBudget (vista : Executable.Vista) (weights : Array Nat) (round count : Nat) : Nat :=
  count*(100020100*((Encoding.vista.encode vista).length+
    ((Encoding.array Encoding.natural).encode weights).length+round.size+(round+1).size+vista.nodes.size+2)^15+2)+1
theorem levelLoop_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round start count : Nat) (inside : start+count ≤ vista.nodes.size)
    (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (indexCounter : saved 1=List.replicate start true) (query : saved 2=round.bits) (flag : saved 3=[])
    (counter : saved 4=List.replicate count true) :
    ∃ time ≤ levelBudget vista weights round count,
      Executes levelLoop
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && rangeCheck vista weights round start count)::tail)
          (loopSaved saved start count)) := by
  induction count generalizing start accepted saved with
  | zero =>
    let store := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
      (round+1).bits [] (accepted::tail) saved
    have empty : store 46=[] := by simp [store,bankFile,counter]
    obtain ⟨ran,halted⟩ := repeat_empty (46:Fin 50) balanceItem store empty
    have restored : loopSaved saved start 0=saved := by
      funext i
      by_cases one : i=1 <;> by_cases four : i=4 <;> simp [loopSaved,one,four,indexCounter,counter]
    refine ⟨1,by simp [levelBudget],⟨1,store⟩,ran,halted,?_⟩
    simp only [rangeCheck,Bool.and_true,restored]
    rfl
  | succ count ih =>
    let store := bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
      (round+1).bits [] (accepted::tail) saved
    let consumedSaved := Function.update saved 4 (List.replicate count true)
    have popped : Function.update store 46 (List.replicate count true)=
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) consumedSaved :=
      bankFile_saved_update _ _ _ _ _ saved 4 _
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ :=
      balanceItem_executes vista weights valid length round start (by omega) accepted tail consumedSaved
        (by simp [consumedSaved,table]) (by simp [consumedSaved,indexCounter])
        (by simp [consumedSaved,query]) (by simp [consumedSaved,flag])
    let nextSaved := Function.update consumedSaved 1 (List.replicate (start+1) true)
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ :=
      ih (start+1) (by omega) (accepted && selectedCheck vista weights round start) nextSaved
        (by simp [nextSaved,consumedSaved,table]) (by simp [nextSaved])
        (by simp [nextSaved,consumedSaved,query]) (by simp [nextSaved,consumedSaved,flag])
        (by simp [nextSaved,consumedSaved])
    have firstRun := repeat_iteration (46:Fin 50) balanceItem store true (List.replicate count true)
      (by simp [store,bankFile,counter,List.replicate_succ]) bodyTime finishBody
      (by rw [popped];exact bodyRun) bodyHalt
    have finalSaved : loopSaved nextSaved (start+1) count=loopSaved saved start (count+1) := by
      funext i
      by_cases one : i=1 <;> by_cases four : i=4 <;>
        simp [loopSaved,nextSaved,consumedSaved,one,four,Nat.add_comm,Nat.add_left_comm]
    have finalStore :
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits []
          (((accepted && selectedCheck vista weights round start) && rangeCheck vista weights round (start+1) count)::tail)
          (loopSaved nextSaved (start+1) count)=
        bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && rangeCheck vista weights round start (count+1))::tail)
          (loopSaved saved start (count+1)) := by
      rw [finalSaved]
      simp only [rangeCheck,Bool.and_assoc]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans finalStore⟩
    · have bodyLimit := bodyBound.trans (Nat.mul_le_mul_left 100020100
        (Nat.pow_le_pow_left (by omega :
          (Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
            round.size+(round+1).size+start+2 ≤
          (Encoding.vista.encode vista).length+((Encoding.array Encoding.natural).encode weights).length+
            round.size+(round+1).size+vista.nodes.size+2) 15))
      dsimp only [levelBudget] at tailBound ⊢
      simp only [Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.AuditBalance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditBalance
theorem rangeCheck_eq_all (vista : Executable.Vista) (weights : Array Nat) (round start count : Nat) :
    rangeCheck vista weights round start count=
      (List.range' start count).all (selectedCheck vista weights round) := by
  induction count generalizing start with
  | zero=>simp [rangeCheck]
  | succ count ih=>simp only [rangeCheck,List.range'_succ,List.all_cons,ih]
theorem rangeCheck_full (vista : Executable.Vista) (weights : Array Nat) (round : Nat) :
    rangeCheck vista weights round 0 vista.nodes.size=Executable.auditBalanceLevel vista weights round := by
  rw [rangeCheck_eq_all,←List.range_eq_range']
  rfl
end Counting.StackMachine.AuditBalance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditBalance
open Routine RealizabilityCheck
theorem levelLoop_all (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (round : Nat) (accepted : Bool) (tail : List Bool) (saved : Fin 8 → List Bool)
    (table : saved 0=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (indexEmpty : saved 1=[]) (query : saved 2=round.bits) (flag : saved 3=[])
    (counter : saved 4=List.replicate vista.nodes.size true) :
    ∃ time ≤ levelBudget vista weights round vista.nodes.size,
      Executes levelLoop
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] (accepted::tail) saved) time
        (bankFile (Encoding.vista.encode vista) ((Encoding.array Encoding.natural).encode weights)
          (round+1).bits [] ((accepted && Executable.auditBalanceLevel vista weights round)::tail)
          (Function.update (Function.update saved 1 (List.replicate vista.nodes.size true)) 4 [])) := by
  simpa only [rangeCheck_full,loopSaved,Nat.zero_add] using
    levelLoop_executes vista weights valid length round 0 vista.nodes.size (by omega) accepted tail saved
      table indexEmpty query flag counter
end Counting.StackMachine.AuditBalance
end


