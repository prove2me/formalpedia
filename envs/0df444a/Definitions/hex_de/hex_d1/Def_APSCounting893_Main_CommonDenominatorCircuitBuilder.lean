-- Prove2me | Definitions.hex_de.hex_d1.Def_APSCounting893_Main_CommonDenominatorCircuitBuilder
-- name    : APSCounting893_Main_CommonDenominatorCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T11:44:08.305581+00:00
-- url     : https://prove2.me/theorems/ded1c4e1-f113-56f8-aae8-6e6c6b8cb738
-- title:
--   Shared circuit construction for a common polynomial denominator
-- statement:
--   Starting from the shared numerator/denominator construction for a circuit, this constructor multiplies the output denominators into one common denominator $Q$. For output $i$, it multiplies its numerator by all the other denominators, producing a cleared numerator $P_i$. It emits $Q$ first and the cleared numerators in the original output order.
--
--   The construction uses only shared multiplication gates and copies the existing DAG. A product subroutine appends one multiplication per factor. A separate output pass retains the common denominator wire and builds the cleared numerators. This avoids expanding any polynomial, even when its degree is exponential in the input description.
--
--   It is the circuit-data construction underlying Remark 1.5's reduction from rational-function circuit outputs to the polynomial system $(uP_1,\ldots,uP_m,uQ-1)$. Polynomial identities, nonvanishing and semantic validity are proved separately.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_f7.hex_6a.Def_APSCounting893_Main_FractionCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
def compileWireProduct {n : ℕ} : List ℕ → List (ArithmeticGate n) → ℕ →
    List (ArithmeticGate n) × ℕ
  | [],gs,a => (gs,a)
  | b::bs,gs,a => compileWireProduct bs (gs++[.mul a b]) gs.length
def compileCommonNumerators {n : ℕ} (all : List (ℕ × ℕ)) :
    List (ℕ × (ℕ × ℕ)) → List (ArithmeticGate n) →
      List (ArithmeticGate n) × List ℕ
  | [],gs => (gs,[])
  | (j,p)::rest,gs =>
    let factors := (all.eraseIdx j).map Prod.snd
    let next := compileWireProduct factors gs p.1
    let tail := compileCommonNumerators all rest next.1
    (tail.1,next.2::tail.2)
def commonDenominatorCircuit {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit n :=
  let data := compileFractionGates C.gates [.constant [1]] []
  let selected := C.outputs.map (fun o => data.2[o]?.getD (0,0))
  let common := compileWireProduct (selected.map Prod.snd) data.1 0
  let numerators := compileCommonNumerators selected (selected.zipIdx.map (fun q => (q.2,q.1))) common.1
  ⟨numerators.1,common.2::numerators.2⟩
lemma compile_common_numerators_count {n : ℕ} (all : List (ℕ × ℕ))
    (inputs : List (ℕ × (ℕ × ℕ))) (gs : List (ArithmeticGate n)) :
    (compileCommonNumerators all inputs gs).2.length=inputs.length := by
  induction inputs generalizing gs with
  | nil => rfl
  | cons p rest ih => simp only [compileCommonNumerators,List.length_cons,ih]
lemma common_denominator_circuit_output_count {n : ℕ} (C : ArithmeticCircuit n) :
    (commonDenominatorCircuit C).outputs.length=C.outputs.length+1 := by
  simp only [commonDenominatorCircuit,List.length_cons,compile_common_numerators_count,
    List.length_map,List.length_zipIdx]
end APSCounting893.Main


