-- Prove2me | Definitions.hex_77.hex_04.Def_APSCounting893_Main_CoefficientLiftCircuitBuilder
-- name    : APSCounting893_Main_CoefficientLiftCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:38:37.637521+00:00
-- url     : https://prove2.me/theorems/77048994-b887-53cb-8670-aef31fe531e1
-- title:
--   A rational circuit lifting power-basis coefficients to one parameter
-- statement:
--   Given a circuit C with n original input variables, construct a rational circuit with one additional input z. Replace each constant-coordinate list c by the rational polynomial
--   $$
--   \sum_{i=0}^{|c|-1}c_i z^i.
--   $$
--   The constructor first parameterizes the original constant gates, preserving their shared arithmetic DAG. A sparse polynomial system supplies the original n coordinates, all coefficient-table polynomials in z, and a zero default coordinate. Compile that sparse system by repeated squaring and compose it with the parameterized circuit.
--
--   The auxiliary sparse constructor represents each power-basis coordinate list by one sparse monomial per list entry. Its exponents are carried as natural numbers and serialized in binary by the existing sparse encoding.
--
--   This definition provides the actual arithmetic circuit for coefficient lifting. Semantic correctness at roots of a defining polynomial and uniform binary-machine construction are separate theorems. The additional weighted constraints required to preserve APS under parameter specialization are not included in this constructor.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, number-field representations and coefficient-field extension, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Compare AGS26 Lemma 6.8, printed p. 50, coefficient lifting to an algebraic parameter. This contribution implements the coefficient-lifting step with a shared arithmetic circuit; the weighted APS specialization step is separate.

import Definitions.hex_5e.hex_6a.Def_APSCounting893_Main_ConstantParameterCircuitBuilder
import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
set_option autoImplicit false
namespace APSCounting893.Main
/-- A rational power-basis coordinate list as a sparse polynomial in one input. -/
def powerBasisSparse {n : ℕ} (cs : List ℚ) (j : Fin n) : List (SparseTerm n) :=
  List.ofFn fun k : Fin cs.length =>
    ⟨[cs[k]],fun i => if i=j then k.val else 0⟩
/-- Original input coordinates followed by the coefficient-coordinate polynomials. -/
def coefficientParameterSparse (n : ℕ) (labels : List (List ℚ)) : SparseSystem (n+1) :=
  List.ofFn (Fin.addCases
    (fun i : Fin n =>
      [{coefficient := [1],exponent := fun k => if k=i.castSucc then 1 else 0}])
    (fun k : Fin (labels.length+1) =>
      powerBasisSparse ((labels[k.val]?).getD []) (Fin.last n)))
@[simp] lemma coefficient_parameter_sparse_length (n : ℕ) (labels : List (List ℚ)) :
    (coefficientParameterSparse n labels).length=n+(labels.length+1) := List.length_ofFn ..
/-- Lift coefficients to a final algebraic-parameter input, retaining a shared circuit. -/
def coefficientLiftCircuit {n : ℕ} (C : ArithmeticCircuit n) : ArithmeticCircuit (n+1) :=
  composeCircuit (constantParameterCircuit C)
    (sparseToArithmeticCircuit (coefficientParameterSparse n C.constantLabels))
end APSCounting893.Main


