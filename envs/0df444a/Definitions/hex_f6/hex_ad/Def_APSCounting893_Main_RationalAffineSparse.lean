-- Prove2me | Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
-- name    : APSCounting893_Main_RationalAffineSparse
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T13:43:07.921677+00:00
-- url     : https://prove2.me/theorems/f6ad60b8-fc5f-4f5c-8c63-0c8574d2b566
-- title:
--   Sparse affine maps and affine circuit reductions
-- statement:
--   The sparse affine map with rational matrix $A$ and bias vector $b$ lists, for every output row, its constant term and its linear coordinate terms:
--   $$
--   x\longmapsto b+Ax.
--   $$
--   Each coordinate monomial has its one-hot exponent vector; zero and negative rational coefficients are permitted. The module also defines two shared-DAG constructors:
--   $$
--   C(x)\longmapsto C(b+Ax),\qquad
--   C(x)\longmapsto A\,C(x).
--   $$
--   Both use the published sparse compiler and shared-DAG composition constructor, preserving succinct circuit representations. Their validity, absence of division gates, ordered output counts and exact polynomial formulas are proved separately. Empty dimensions and output lists are included.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Proposition 3.14 input reduction and proof of Theorem 1.3, printed pp. 12–14 and 26–27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_68.hex_44.Def_APSCounting893_Main_SparseCircuitBuilder
import Definitions.hex_db.hex_88.Def_APSCounting893_Main_CircuitSubstitutionBuilder
set_option autoImplicit false
namespace APSCounting893.Main
/-- The sparse linear terms of a rational affine map, including its constant term. -/
def rationalAffineSparse {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) : SparseSystem n :=
  List.ofFn (fun j : Fin m =>
    ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
      List.ofFn (fun i : Fin n =>
        ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)))
lemma rational_affine_sparse_length {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    (rationalAffineSparse a b).length=m := List.length_ofFn ..
def rationalAffineInputCircuit {n r : ℕ} (C : ArithmeticCircuit n)
    (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ) : ArithmeticCircuit r :=
  composeCircuit C (sparseToArithmeticCircuit (rationalAffineSparse a b))
def rationalLinearOutputCircuit {n q : ℕ} (C : ArithmeticCircuit n)
    (a : Fin q × Fin C.outputs.length → ℚ) : ArithmeticCircuit n :=
  composeCircuit (sparseToArithmeticCircuit (rationalAffineSparse a (fun _ => 0))) C
end APSCounting893.Main


