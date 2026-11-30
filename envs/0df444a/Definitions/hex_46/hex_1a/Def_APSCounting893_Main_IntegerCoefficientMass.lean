-- Prove2me | Definitions.hex_46.hex_1a.Def_APSCounting893_Main_IntegerCoefficientMass
-- name    : APSCounting893_Main_IntegerCoefficientMass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:24:41.989067+00:00
-- url     : https://prove2.me/theorems/461a4442-d37b-58dd-abe4-ebf5de26296a
-- title:
--   Coefficient mass for the shared integral circuit semantics
-- statement:
--   For an integer multivariate polynomial $P$, its coefficient mass is
--   $$
--   \mu(P)=\sum_e|[X^e]P|.
--   $$
--   For an integer polynomial fraction $(P,Q)$, the pair mass is $\max\{\mu(P),\mu(Q)\}$. These definitions extend the existing shared integral circuit semantics used by the image-dimension machinery.
--
--   Coefficient mass bounds each coefficient and permits a gatewise size estimate before Kronecker packing. Subadditivity, submultiplicativity, and all circuit bounds are proved as separate theorems.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, printed p. 15 / PDF p. 15, gatewise rational denominator clearing and exponential coefficient-height bound; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Definitions.hex_34.hex_f1.Def_APSCounting893_Main_ModularJacobianData
set_option autoImplicit false
namespace APSCounting893.Main

noncomputable def integerPolynomialMass {σ : Type} (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ e ∈ p.support,(p.coeff e).natAbs
namespace IntegerPolynomialPair
noncomputable def coefficientMass {n : ℕ} (p : IntegerPolynomialPair n) : ℕ :=
  max (integerPolynomialMass p.1) (integerPolynomialMass p.2)
end IntegerPolynomialPair
end APSCounting893.Main


