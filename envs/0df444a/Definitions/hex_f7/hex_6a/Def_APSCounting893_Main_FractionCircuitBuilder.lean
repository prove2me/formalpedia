-- Prove2me | Definitions.hex_f7.hex_6a.Def_APSCounting893_Main_FractionCircuitBuilder
-- name    : APSCounting893_Main_FractionCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T11:27:20.916167+00:00
-- url     : https://prove2.me/theorems/f76a03bc-1f4c-58eb-bd72-ad04e50738d6
-- title:
--   Shared numerator and denominator circuit construction
-- statement:
--   A circuit with division gates is translated gate by gate into a shared arithmetic DAG whose wires represent polynomial numerators and denominators. Variable and constant gates receive denominator one; addition, subtraction, multiplication and division use the usual cross-multiplication formulas. Every original gate contributes at most four new gates, with shared wires rather than expanded polynomial expressions.
--
--   The resulting circuit emits two ordered outputs for each original output, a numerator followed by a denominator. Its construction depends only on the circuit data and works uniformly for every supported coefficient presentation. Its two-output indexing functions identify the corresponding positions exactly. Correctness and nonvanishing of denominators are subsequent theorem obligations.
--
--   This implements the division-clearing construction used in Remark 1.5 and the proof of Theorem 1.3.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3, and proof of Theorem 1.3, printed pp. 26–27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
namespace APSCounting893.Main
def compileFractionGate {n : ℕ} (gs : List (ArithmeticGate n))
    (pairs : List (ℕ × ℕ)) (g : ArithmeticGate n) :
    List (ArithmeticGate n) × (ℕ × ℕ) :=
  match g with
  | .variable i => (gs++[.variable i],(gs.length,0))
  | .constant cs => (gs++[.constant cs],(gs.length,0))
  | .add a b =>
    let A := pairs[a]?.getD (0,0)
    let B := pairs[b]?.getD (0,0)
    (gs++[.mul A.1 B.2,.mul B.1 A.2,.add gs.length (gs.length+1),.mul A.2 B.2],
      (gs.length+2,gs.length+3))
  | .sub a b =>
    let A := pairs[a]?.getD (0,0)
    let B := pairs[b]?.getD (0,0)
    (gs++[.mul A.1 B.2,.mul B.1 A.2,.sub gs.length (gs.length+1),.mul A.2 B.2],
      (gs.length+2,gs.length+3))
  | .mul a b =>
    let A := pairs[a]?.getD (0,0)
    let B := pairs[b]?.getD (0,0)
    (gs++[.mul A.1 B.1,.mul A.2 B.2],(gs.length,gs.length+1))
  | .div a b =>
    let A := pairs[a]?.getD (0,0)
    let B := pairs[b]?.getD (0,0)
    (gs++[.mul A.1 B.2,.mul A.2 B.1],(gs.length,gs.length+1))
def compileFractionGates {n : ℕ} (input : List (ArithmeticGate n))
    (gs : List (ArithmeticGate n)) (pairs : List (ℕ × ℕ)) :
    List (ArithmeticGate n) × List (ℕ × ℕ) :=
  input.foldl (fun state g =>
    let next := compileFractionGate state.1 state.2 g
    (next.1,state.2++[next.2])) (gs,pairs)
def fractionPairOutputWires (wires : List (ℕ × ℕ)) : List ℕ → List ℕ
  | [] => []
  | o::rest =>
    let w := wires[o]?.getD (0,0)
    w.1::w.2::fractionPairOutputWires wires rest
def fractionPairCircuit {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit n :=
  let data := compileFractionGates C.gates [.constant [1]] []
  ⟨data.1,fractionPairOutputWires data.2 C.outputs⟩
lemma fraction_pair_output_wires_count (wires : List (ℕ × ℕ)) (outputs : List ℕ) :
    (fractionPairOutputWires wires outputs).length=2*outputs.length := by
  induction outputs with
  | nil => rfl
  | cons o outputs ih => simp only [fractionPairOutputWires,List.length_cons,ih];omega
lemma fraction_pair_circuit_output_count {n : ℕ} (C : ArithmeticCircuit n) :
    (fractionPairCircuit C).outputs.length=2*C.outputs.length :=
  fraction_pair_output_wires_count _ _
def fractionNumeratorOutput {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    Fin (fractionPairCircuit C).outputs.length :=
  ⟨2*j.val,by rw [fraction_pair_circuit_output_count];omega⟩
def fractionDenominatorOutput {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    Fin (fractionPairCircuit C).outputs.length :=
  ⟨2*j.val+1,by rw [fraction_pair_circuit_output_count];omega⟩
end APSCounting893.Main


