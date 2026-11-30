-- Prove2me | Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
-- name    : APSCounting893_Main_ConstantParameterCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:15:11.838924+00:00
-- url     : https://prove2.me/theorems/5e6a60c2-bc91-52df-bd03-9c701dab9a04
-- title:
--   Replacing circuit constants by coefficient parameters
-- statement:
--   For an arithmetic circuit with n input coordinates, list the coordinate vectors at its constant gates in gate order, retaining repetitions. If there are c such entries, construct a circuit with n+c+1 inputs by replacing each constant gate by the parameter for its first occurrence in this table. Original input gates retain their first n coordinates. Operation gates, wire indices, output indices and the total gate count are preserved.
--
--   The final parameter slot handles a missing table entry in the general gate constructor. Every constant of the constructed circuit comes from the original table, so that final slot is unused for the circuit transformation itself.
--
--   The associated parameter assignment keeps the original input values and assigns each parameter the value of its constant-coordinate vector in a chosen common ring. This supplies the circuit interface for lifting number-field power-basis coefficients to polynomials in an algebraic parameter. Semantic correctness and polynomial-time encoding are separate theorem contributions.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field representations and coefficient-field extension, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a circuit-level parameterization step for lifting power-basis coefficients; compare AGS26, Lemma 6.8, printed p. 50. The constant table and its binary converter implement that step while preserving shared gates.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
namespace APSCounting893.Main
/-- Constant-coordinate lists appearing at gates; repetitions are retained. -/
def ArithmeticCircuit.constantLabels {n : ℕ} (C : ArithmeticCircuit n) : List (List ℚ) :=
  C.gates.filterMap fun g => match g with | .constant cs => some cs | _ => none
/-- First-position parameterization, with one final coordinate for absent labels. -/
def ArithmeticGate.parameterizeConstant {n : ℕ} (labels : List (List ℚ)) :
    ArithmeticGate n → ArithmeticGate (n+(labels.length+1))
  | .variable i => .variable (Fin.castAdd (labels.length+1) i)
  | .constant cs => .variable
      (Fin.natAdd n ⟨labels.idxOf cs,Nat.lt_succ_of_le List.idxOf_le_length⟩)
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .div a b => .div a b
/-- Keep the DAG and replace constant gates by fresh input parameters. -/
def constantParameterCircuit {n : ℕ} (C : ArithmeticCircuit n) :
    ArithmeticCircuit (n+(C.constantLabels.length+1)) where
  gates := C.gates.map (ArithmeticGate.parameterizeConstant C.constantLabels)
  outputs := C.outputs
@[simp] lemma constant_parameter_circuit_gate_count {n : ℕ} (C : ArithmeticCircuit n) :
    (constantParameterCircuit C).gates.length=C.gates.length := List.length_map ..
@[simp] lemma constant_parameter_circuit_outputs {n : ℕ} (C : ArithmeticCircuit n) :
    (constantParameterCircuit C).outputs=C.outputs := rfl
/-- Interpret parameter slots by the corresponding constant-coordinate lists. -/
def constantParameterAssignment {R : Type} {n : ℕ} (labels : List (List ℚ))
    (vars : Fin n → R) (constants : List ℚ → R) : Fin (n+(labels.length+1)) → R :=
  Fin.addCases vars (fun j => constants ((labels[j.val]?).getD []))
end APSCounting893.Main


