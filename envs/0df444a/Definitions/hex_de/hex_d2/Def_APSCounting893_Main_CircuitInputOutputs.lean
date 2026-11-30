-- Prove2me | Definitions.hex_de.hex_d2.Def_APSCounting893_Main_CircuitInputOutputs
-- name    : APSCounting893_Main_CircuitInputOutputs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:55:48.169486+00:00
-- url     : https://prove2.me/theorems/ded29f14-db1a-5fba-9d3a-0aa5687ca5d4
-- title:
--   Exposing arithmetic circuit inputs as additional outputs
-- statement:
--   Given a circuit with n inputs and m outputs, retain every original gate and output, append one variable gate for each input coordinate, and expose those n new wires as additional outputs. Thus the resulting circuit represents
--   $$
--   x\longmapsto(F(x),x).
--   $$
--   The constructor adds exactly n gates and n outputs, with the new output-wire indices equal to the original gate count plus the corresponding coordinate index.
--
--   This structural operation makes the input coordinates available to a later output-side polynomial map without duplicating the original shared computation. Correctness and machine construction are separate proof obligations.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension, and Theorem 3.11, printed p. 13. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a shared-circuit implementation of the derived weighted coefficient-lifting reduction, whose APS equivalence is proved separately; no claim that the source literally gives these circuit constructors is made.

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
namespace APSCounting893.Main
/-- Keep all original outputs and expose each input coordinate as an extra output. -/
def circuitWithInputOutputs {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit n :=
  ⟨C.gates++List.ofFn ArithmeticGate.variable,
    C.outputs++List.ofFn (fun i : Fin n => C.gates.length+i.val)⟩
@[simp] lemma circuit_with_input_output_count {n : ℕ} (C : ArithmeticCircuit n) :
    (circuitWithInputOutputs C).outputs.length=C.outputs.length+n := by
  simp only [circuitWithInputOutputs,List.length_append,List.length_ofFn]
@[simp] lemma circuit_with_input_gate_count {n : ℕ} (C : ArithmeticCircuit n) :
    (circuitWithInputOutputs C).gates.length=C.gates.length+n := by
  simp only [circuitWithInputOutputs,List.length_append,List.length_ofFn]
end APSCounting893.Main


