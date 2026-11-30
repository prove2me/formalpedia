-- Prove2me | Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
-- name    : APSCounting893_Main_CircuitSubstitutionBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T13:19:36.441858+00:00
-- url     : https://prove2.me/theorems/db88c2e4-992f-5c9e-bd86-b634ad615d57
-- title:
--   Shared-DAG circuit substitution and composition
-- statement:
--   This module defines composition of two shared arithmetic-circuit DAGs. Given a circuit $C$ on $n$ variables and a circuit $B$ on $r$ variables with $n$ ordered outputs, the composed circuit computes $C(B(x))$. It retains the gates of $B$, appends one zero gate, and then emits one gate per gate of $C$. Variable gates are replaced by aliases to the corresponding output wires of $B$; operation wires are shifted by the prefix length. Constants and output order are preserved.
--
--   The constructor satisfies the structural identities
--   $$
--   |\operatorname{gates}(C\circ B)|=|\operatorname{gates}(B)|+1+|\operatorname{gates}(C)|,\qquad
--   |\operatorname{outputs}(C\circ B)|=|\operatorname{outputs}(C)|.
--   $$
--   Its semantic validity and output-polynomial substitution identity are proved separately. The constructor is used to implement affine input restrictions and linear output projections without polynomial expansion.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 1.3 and its proof, printed pp. 3 and 26–27; preliminary variable-label normalization for the ordinary binary circuit model and the input reduction of Proposition 3.14. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
namespace APSCounting893.Main
/-- Replace variables by existing wires, shift old operation wires, and retain one gate per old gate. -/
def ArithmeticGate.substituteInputWires {n r : ℕ} (offset zeroWire : ℕ) (inputs : List ℕ) :
    ArithmeticGate n → ArithmeticGate r
  | .variable i => .add (inputs[i.val]?.getD 0) zeroWire
  | .constant cs => .constant cs
  | .add a b => .add (offset+a) (offset+b)
  | .sub a b => .sub (offset+a) (offset+b)
  | .mul a b => .mul (offset+a) (offset+b)
  | .div a b => .div (offset+a) (offset+b)
def circuitSubstituteInputs {n r : ℕ} (C : ArithmeticCircuit n)
    (base : List (ArithmeticGate r)) (inputs : List ℕ) (zeroWire : ℕ) : ArithmeticCircuit r :=
  ⟨base++C.gates.map (ArithmeticGate.substituteInputWires base.length zeroWire inputs),
    C.outputs.map (fun o => base.length+o)⟩
lemma circuit_substitute_inputs_output_count {n r : ℕ} (C : ArithmeticCircuit n)
    (base : List (ArithmeticGate r)) (inputs : List ℕ) (zeroWire : ℕ) :
    (circuitSubstituteInputs C base inputs zeroWire).outputs.length=C.outputs.length :=
  List.length_map ..
lemma circuit_substitute_inputs_gate_count {n r : ℕ} (C : ArithmeticCircuit n)
    (base : List (ArithmeticGate r)) (inputs : List ℕ) (zeroWire : ℕ) :
    (circuitSubstituteInputs C base inputs zeroWire).gates.length=base.length+C.gates.length := by
  simp only [circuitSubstituteInputs,List.length_append,List.length_map]
/-- Compose two shared DAGs, with a single extra zero gate for variable-wire aliases. -/
def composeCircuit {n r : ℕ} (C : ArithmeticCircuit n) (B : ArithmeticCircuit r) : ArithmeticCircuit r :=
  circuitSubstituteInputs C (B.gates++[.constant []]) B.outputs B.gates.length
lemma compose_circuit_output_count {n r : ℕ} (C : ArithmeticCircuit n) (B : ArithmeticCircuit r) :
    (composeCircuit C B).outputs.length=C.outputs.length :=
  circuit_substitute_inputs_output_count ..
end APSCounting893.Main


