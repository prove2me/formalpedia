-- Prove2me | Definitions.hex_4c.hex_55.Def_APSCounting893_Main_GenericFiberCoordinate
-- name    : APSCounting893_Main_GenericFiberCoordinate
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T19:02:13.418787+00:00
-- url     : https://prove2.me/theorems/4c554bde-9b9c-5a34-8095-1ae8af547409
-- title:
--   The actual generic fiber of a polynomial map
-- statement:
--   For a polynomial map $F=(f_1,\ldots,f_m)$ in n variables over a field k, let $E=k(z_1,\ldots,z_n)$ be the actual fraction field of the polynomial algebra in an independent generic tuple z. In $E[x_1,\ldots,x_n]$, define
--   $$
--   J_F=(f_i(x)-f_i(z):1\le i\le m),\qquad B_F=E[x]/J_F.
--   $$
--   The represented polynomials, their generated ideal and the actual quotient algebra define the generic fiber $F(x)=F(z)$ used to compute image dimension in arbitrary characteristic. The variables z are represented by the canonical polynomial-to-fraction-field embedding; x remain independent polynomial variables over E.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 6.7, printed p. 27, first bullet, the generic fiber F(x)=F(z) over k(z). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf.

import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Localization.FractionRing
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def genericFiberPolynomial {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) (i : Fin m) :
    MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin n) k)) :=
  MvPolynomial.map (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) (F i)-
    MvPolynomial.C (algebraMap (MvPolynomial (Fin n) k)
      (FractionRing (MvPolynomial (Fin n) k)) (F i))
noncomputable def genericFiberIdeal {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :
    Ideal (MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin n) k))) :=
  Ideal.span (Set.range (genericFiberPolynomial F))
abbrev GenericFiberCoordinateRing {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) :=
  MvPolynomial (Fin n) (FractionRing (MvPolynomial (Fin n) k)) ⧸ genericFiberIdeal F
lemma genericFiberPolynomial_eval {k : Type} [Field k] {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) k) (i : Fin m)
    (x : Fin n → FractionRing (MvPolynomial (Fin n) k)) :
    MvPolynomial.eval x (genericFiberPolynomial F i)=
      MvPolynomial.eval₂ (algebraMap k (FractionRing (MvPolynomial (Fin n) k))) x (F i)-
        algebraMap (MvPolynomial (Fin n) k) (FractionRing (MvPolynomial (Fin n) k)) (F i) := by
  simp only [genericFiberPolynomial,map_sub,MvPolynomial.eval_map,MvPolynomial.eval_C]
end APSCounting893.Main


