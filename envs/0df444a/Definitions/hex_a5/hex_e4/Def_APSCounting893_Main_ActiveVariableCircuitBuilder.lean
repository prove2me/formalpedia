-- Prove2me | Definitions.hex_a5.hex_e4.Def_APSCounting893_Main_ActiveVariableCircuitBuilder
-- name    : APSCounting893_Main_ActiveVariableCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T13:04:31.15218+00:00
-- url     : https://prove2.me/theorems/a5e4111f-69b4-5192-b04a-3173e4c913e0
-- title:
--   Circuit variable compression by occurring labels
-- statement:
--   For a typed arithmetic circuit $C$, retain its list of variable-gate labels in gate order, including repetitions. Rename each label to its first position in this list and use one extra default coordinate. The resulting circuit has at most one plus the number of gates as its input arity, with the same wires, constants and outputs.
--
--   The constructor removes a possible mismatch between binary nominal arity and the size of the actual circuit DAG. Its first-occurrence implementation compares binary labels and scans the finite gate list. Validity, preservation of the polynomial image and native polynomial-time encoding are proved separately.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
/-- Variable labels appearing at gates, in gate order; repetitions are retained. -/
def ArithmeticCircuit.variableLabels {n : ℕ} (C : ArithmeticCircuit n) : List (Fin n) :=
  C.gates.filterMap fun g => match g with | .variable i => some i | _ => none
/-- A default last coordinate makes this total even when no variable gate occurs. -/
def ArithmeticCircuit.compactVariable {n : ℕ} (C : ArithmeticCircuit n) (i : Fin n) :
    Fin (C.variableLabels.length+1) :=
  ⟨C.variableLabels.idxOf i,Nat.lt_succ_of_le List.idxOf_le_length⟩
/-- Rename occurring variables to their first position, preserving every wire and constant. -/
def activeVariableCircuit {n : ℕ} (C : ArithmeticCircuit n) :
    ArithmeticCircuit (C.variableLabels.length+1) :=
  C.mapVariables C.compactVariable
end APSCounting893.Main


