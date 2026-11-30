-- Prove2me | Definitions.hex_0d.hex_4e.Def_APSCounting893_Main_PolynomialSystemNormalizationData
-- name    : APSCounting893_Main_PolynomialSystemNormalizationData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T18:39:41.904528+00:00
-- url     : https://prove2.me/theorems/0d4e694d-68ae-5365-926d-991c25e471d9
-- title:
--   Translation and linear scaling of polynomial systems
-- statement:
--   For a polynomial $p$ over a commutative ring and a point $r$, define its translation by
--   $$p_r(x)=p(x+r).$$
--   For a system $H=(H_1,\ldots,H_n)$ and a matrix $B$, define the translated and scaled system
--   $$\widetilde H_i(x)=\sum_j B_{ij}H_j(x+r).$$
--   These are actual polynomial substitutions and finite linear combinations. Taking $B$ to be the inverse Jacobian at an initial simple root gives the normalization used by the source's explicit implicit-function coefficient formula. This file contains only the two lightweight polynomial operations.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.8, printed p. 36 / PDF p. 38, https://arxiv.org/pdf/2602.17904. Translation and inverse-Jacobian scaling are used there before Lemma 5.9, and hence in Corollary 5.13 invoked by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Matrix.Basic
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def shiftPolynomial {K σ : Type} [CommRing K] (r : σ → K)
    (p : MvPolynomial σ K) : MvPolynomial σ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun j=>MvPolynomial.X j+MvPolynomial.C (r j)) p
noncomputable def shiftScalePolynomialSystem {K : Type} [CommRing K] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin n) K) (r : Fin n → K) (B : Matrix (Fin n) (Fin n) K) :
    Fin n → MvPolynomial (Fin n) K :=
  fun i=>∑ j : Fin n,MvPolynomial.C (B i j)*shiftPolynomial r (H j)
end APSCounting893.Main


