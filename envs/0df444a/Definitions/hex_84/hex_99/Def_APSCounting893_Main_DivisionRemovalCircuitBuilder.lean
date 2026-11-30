-- Prove2me | Definitions.hex_84.hex_99.Def_APSCounting893_Main_DivisionRemovalCircuitBuilder
-- name    : APSCounting893_Main_DivisionRemovalCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T12:00:34.939317+00:00
-- url     : https://prove2.me/theorems/8499174e-1ccb-5924-ac38-89165aed2986
-- title:
--   The shared circuit construction that removes division gates while preserving APS
-- statement:
--   This constructor implements the common-denominator APS transformation. It first builds the division-free circuit with outputs $Q,Qf_1,\ldots,Qf_m$. It shifts every original variable label to make room for one new variable $u$, appends a variable gate and a unit constant, constructs the constraint $uQ-1$, and multiplies the remaining outputs by $u$. The resulting output list is
--   $$
--   (uQ-1,\ uQf_1,\ldots,uQf_m).
--   $$
--   The definition retains the existing shared DAG and appends multiplication gates. Its variable-map and output-scaling routines operate only on finite circuit data. Structural indexing lemmas record the exact output count. Polynomial identities, circuit validity, APS equivalence and uniform native encoding are subsequent theorem obligations.
--
--   This is Remark 1.5's division-removal construction, with the constraint listed first and all original outputs retaining their relative order.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5, printed p. 3, and coefficient-field extensions in Remarks 1.6 and 6.7, printed pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_de.hex_d1.Def_APSCounting893_Main_CommonDenominatorCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
def ArithmeticGate.mapVariables {n k : ℕ} (e : Fin n → Fin k) : ArithmeticGate n → ArithmeticGate k
  | .variable i => .variable (e i)
  | .constant cs => .constant cs
  | .add a b => .add a b
  | .sub a b => .sub a b
  | .mul a b => .mul a b
  | .div a b => .div a b
def ArithmeticCircuit.mapVariables {n k : ℕ} (e : Fin n → Fin k)
    (C : ArithmeticCircuit n) : ArithmeticCircuit k :=
  ⟨C.gates.map (ArithmeticGate.mapVariables e),C.outputs⟩
def compileScaleOutputs {n : ℕ} (u : ℕ) :
    List ℕ → List (ArithmeticGate n) → List (ArithmeticGate n) × List ℕ
  | [],gs => (gs,[])
  | o::outputs,gs =>
    let tail := compileScaleOutputs u outputs (gs++[.mul u o])
    (tail.1,gs.length::tail.2)
def ArithmeticCircuit.withDenominatorVariable {n : ℕ} (B : ArithmeticCircuit n) :
    ArithmeticCircuit (n+1) :=
  let gs := B.gates.map (ArithmeticGate.mapVariables Fin.succ)
  let initial := gs++[.variable 0,.constant [1],.mul gs.length (B.outputs.headD 0),
    .sub (gs.length+2) (gs.length+1)]
  let tail := compileScaleOutputs gs.length B.outputs.tail initial
  ⟨tail.1,(gs.length+3)::tail.2⟩
def divisionRemovedCircuit {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit (n+1) :=
  (commonDenominatorCircuit C).withDenominatorVariable
lemma compile_scale_outputs_count {n : ℕ} (u : ℕ) (outputs : List ℕ) (gs : List (ArithmeticGate n)) :
    (compileScaleOutputs u outputs gs).2.length=outputs.length := by
  induction outputs generalizing gs with
  | nil => rfl
  | cons o outputs ih => simp only [compileScaleOutputs,List.length_cons,ih]
lemma division_removed_circuit_output_count {n : ℕ} (C : ArithmeticCircuit n) :
    (divisionRemovedCircuit C).outputs.length=C.outputs.length+1 := by
  simp only [divisionRemovedCircuit,ArithmeticCircuit.withDenominatorVariable,List.length_cons,
    compile_scale_outputs_count,List.length_tail,common_denominator_circuit_output_count,
    Nat.add_sub_cancel]
end APSCounting893.Main


