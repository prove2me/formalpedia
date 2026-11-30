-- Prove2me | Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
-- name    : APSCounting893_Main_SparseCircuitBuilder
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T10:37:05.874132+00:00
-- url     : https://prove2.me/theorems/684481d5-e9dd-5234-849c-040d1045785b
-- title:
--   Division-free DAG construction from sparse polynomial systems
-- statement:
--   This module constructs an arithmetic DAG from a sparse polynomial system with binary exponents. A monomial starts from its supplied coefficient, then accumulates each variable power using the shared repeated-squaring fragment. A polynomial starts from zero and adds its monomials. A system compiles its output polynomials in order while retaining all previously appended gates.
--
--   Zero is represented by the empty coefficient-coordinate list, so the construction does not need a distinguished nonzero coefficient or a characteristic assumption. The code uses only variable, constant, addition and multiplication gates. It is independent of the coefficient presentation: scalar coordinates are copied from the sparse input.
--
--   The functions expose the variable-power, monomial, polynomial and system stages, together with the final typed arithmetic circuit. This is the circuit construction used for the sparse representation in the proof of Theorem 1.3.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remarks 1.4–1.6 and proof of Theorem 1.3 (sparse binary exponents by repeated squaring), printed pp. 3 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_50.hex_08.Def_APSCounting893_Main_BinaryPowerCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
def compileVariablePowers {n : ℕ} (exponent : Fin n → ℕ) :
    List (Fin n) → List (ArithmeticGate n) → ℕ → List (ArithmeticGate n) × ℕ
  | [],gs,a => (gs,a)
  | i::rest,gs,a =>
      let next := compileBinaryPowers (exponent i).bits
        (gs++[ArithmeticGate.variable i]) a gs.length
      compileVariablePowers exponent rest next.1 next.2
def compileSparseTerm {n : ℕ} (term : SparseTerm n)
    (gs : List (ArithmeticGate n)) : List (ArithmeticGate n) × ℕ :=
  compileVariablePowers term.exponent (List.ofFn id)
    (gs++[ArithmeticGate.constant term.coefficient]) gs.length
def compileSparseTerms {n : ℕ} :
    List (SparseTerm n) → List (ArithmeticGate n) → ℕ → List (ArithmeticGate n) × ℕ
  | [],gs,a => (gs,a)
  | term::rest,gs,a =>
      let next := compileSparseTerm term gs
      compileSparseTerms rest (next.1++[ArithmeticGate.add a next.2]) next.1.length
def compileSparseOutput {n : ℕ} (terms : List (SparseTerm n))
    (gs : List (ArithmeticGate n)) : List (ArithmeticGate n) × ℕ :=
  compileSparseTerms terms (gs++[ArithmeticGate.constant []]) gs.length
def compileSparseOutputs {n : ℕ} :
    SparseSystem n → List (ArithmeticGate n) → List (ArithmeticGate n) × List ℕ
  | [],gs => (gs,[])
  | terms::rest,gs =>
      let next := compileSparseOutput terms gs
      let last := compileSparseOutputs rest next.1
      (last.1,next.2::last.2)
def sparseToArithmeticCircuit {n : ℕ} (S : SparseSystem n) : ArithmeticCircuit n :=
  let data := compileSparseOutputs S []
  ⟨data.1,data.2⟩
end APSCounting893.Main


