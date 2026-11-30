-- Prove2me | Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
-- name    : APSCounting893_Main_ResultantHomotopyInitialData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T18:29:20.328731+00:00
-- url     : https://prove2.me/theorems/cb96a50a-64bc-5f2c-96d0-81b1bc3985d3
-- title:
--   Initial forms and selected-root coordinates for the resultant homotopy
-- statement:
--   For $n$ affine variables and a rational scalar $k$, define the affine specialization of the source's Vandermonde linear form by
--   $$\ell_{n,k}(x)=k^n+\sum_{j=0}^{n-1}k^j x_j.$$
--   For a finite scalar block $A$, the corresponding initial equation is
--   $$g_A(x)=\prod_{k\in A}\ell_{n,k}(x).$$
--   A choice of one scalar $r_i$ from each block determines a monic polynomial
--   $$q_r(T)=\prod_{i=0}^{n-1}(T-r_i).$$
--   Its lower coefficients $([T^0]q_r,\ldots,[T^{n-1}]q_r)$ define the selected-root coordinate vector. These lightweight definitions expose the actual initial equations and explicit root coordinates used by the homotopy resultant construction. The source's blocks are disjoint consecutive integer intervals, viewed here inside the rationals.
-- source:
--   Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Definition 5.1 and Lemma 5.2, printed p. 33 / PDF p. 35, https://arxiv.org/pdf/2602.17904. The selected-root coordinates are the explicit coefficient form of the Vandermonde solution in Lemma 5.2. Used by Corollary 5.13, invoked in Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Basic
set_option autoImplicit false
namespace APSCounting893.Main
/-- AGS Definition 5.1, after specializing the last homogeneous coordinate to one. -/
noncomputable def initialAffineLinearForm {n : ℕ} (k : ℚ) : MvPolynomial (Fin n) ℚ :=
  MvPolynomial.C (k^n)+∑ j : Fin n,MvPolynomial.C (k^j.val)*MvPolynomial.X j
noncomputable def initialAffineSystemEquation {n : ℕ} (A : Finset ℚ) : MvPolynomial (Fin n) ℚ :=
  ∏ k ∈ A,initialAffineLinearForm (n:=n) k
/-- The unique selected-root solution is the vector of lower coefficients of the monic product. -/
noncomputable def initialRootCoordinates {n : ℕ} (r : Fin n → ℚ) : Fin n → ℚ :=
  fun j=>(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val
end APSCounting893.Main


