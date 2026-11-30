-- Prove2me | Definitions.hex_c5.hex_8f.Def_APSCounting893_Main_WeightedParameterSystem
-- name    : APSCounting893_Main_WeightedParameterSystem
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:21:51.426172+00:00
-- url     : https://prove2.me/theorems/c58fe074-b03f-56a3-a2e6-414d91999cbc
-- title:
--   An algebraic-parameter APS system with pole-control outputs
-- statement:
--   Let F be an m-output polynomial map in n variables over a field, let g be a univariate polynomial, select an input coordinate j, and fix a natural number D. The weighted parameter system is
--   $$
--   G(Y)=\left(F(Y),\ g(Y_j),\ \bigl(g(Y_j)Y_i^{\deg(g)D}\bigr)_{i=1}^n\right).
--   $$
--   It retains the original n input labels and has m+1+n outputs. The companion specialization map substitutes the constant beta for the j-th variable in every output polynomial of F, retaining the original labels.
--
--   The additional weighted outputs are intended to control specialization error when approximate input coordinates diverge. They include the selected parameter coordinate itself. These definitions alone assert no equivalence or complexity bound.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension, and Theorem 3.11, printed p. 13, valuative characterization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The displayed weighted system is a derived specialization construction for implementing coefficient lifting; it is not claimed as a literal formula from the source. Its correctness uses the separately proved weighted algebraic-parameter specialization theorem.

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
namespace APSCounting893.Main
/-- Append an algebraic parameter equation and pole-control outputs. -/
noncomputable def weightedParameterSystem {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (g : Polynomial K) (j : Fin n) (D : ℕ) :
    PolynomialMap K n (m+(1+n)) :=
  Fin.addCases F (Fin.addCases
    (fun _ : Fin 1 => Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)
    (fun i : Fin n =>
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X j) g)*
        MvPolynomial.X i^(g.natDegree*D)))
/-- Set one input coordinate to a constant, retaining the original labels. -/
noncomputable def specializeParameterMap {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (j : Fin n) (β : K) : PolynomialMap K n m :=
  fun k => MvPolynomial.eval₂Hom MvPolynomial.C
    (Function.update (MvPolynomial.X : Fin n → Polynomials K n) j (MvPolynomial.C β)) (F k)
end APSCounting893.Main


