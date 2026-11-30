-- Prove2me | Definitions.hex_55.hex_cc.Def_APSCounting893_Main_NumberFieldReductionCircuit
-- name    : APSCounting893_Main_NumberFieldReductionCircuit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T17:02:02.124311+00:00
-- url     : https://prove2.me/theorems/55cce6cb-dee3-5460-b41c-40f99dbf7f18
-- title:
--   The rational APS reduction circuit for a presented number field
-- statement:
--   For a rational defining polynomial f and an n-input arithmetic circuit C, first form the rational coefficient-lift circuit L with final input z. Put
--   $$
--   D=2^{|L.\mathrm{gates}|},\qquad d=\deg f.
--   $$
--   The number-field APS reduction circuit is the weighted parameter circuit representing
--   $$
--   \left(\widetilde F(x,z),\ f(z),\
--   (f(z)x_i^{dD})_{i=1}^n,\ f(z)z^{dD}\right).
--   $$
--   All outputs are formed through the shared sparse compiler and circuit composition. The exponential value D is an internal degree bound, rather than an input promise. Correctness and uniform polynomial-time binary construction are separate theorem contributions.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, coefficient-field extension; Theorem 3.11, printed p. 13, valuation and closure; Remarks 1.4–1.6, printed p. 3, succinct arithmetic circuits. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is a derived explicit circuit reduction implementing the number-field extension, with weighted pole control proved separately; compare coefficient lifting in AGS26 Lemma 6.8, printed p. 50.

import Definitions.hex_10.hex_46.Def_APSCounting893_Main_WeightedParameterCircuitBuilder
set_option autoImplicit false
namespace APSCounting893.Main
/-- A shared rational APS instance with explicit algebraic-parameter pole control. -/
noncomputable def numberFieldAPSReductionCircuit {n : ℕ}
    (f : Polynomial ℚ) (C : ArithmeticCircuit n) : ArithmeticCircuit (n+1) :=
  let L := coefficientLiftCircuit C
  weightedParameterCircuit L (polynomialCoordinateList f) (Fin.last n)
    (f.natDegree*2^L.gates.length)
end APSCounting893.Main


