-- Prove2me | Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
-- name    : APSCounting893_Main_FormalLaurentResidueData
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T20:08:37.478133+00:00
-- url     : https://prove2.me/theorems/0c32612f-6e15-5395-a524-e1717cce2f57
-- title:
--   Finite multivariate Laurent calculus and formal residue
-- statement:
--   Let $R$ be a commutative coefficient ring and let $n$ be a nonnegative integer. A finite multivariate Laurent polynomial is a finite sum
--   $$p(X)=\sum_{e\in\mathbb Z^n}a_eX^e.$$
--   The coordinate Euler and partial operators are the $R$-linear maps specified on monomials by
--   $$E_i(a_eX^e)=e_i a_eX^e,\qquad
--   \partial_i(a_eX^e)=e_i a_eX^{e-\mathbf e_i}.$$
--   Formal residue extracts the coefficient
--   $$\operatorname{Res}_X p=[X_1^{-1}\cdots X_n^{-1}]p.$$
--   The module also defines the gradient and the actual Jacobian determinant
--   $$J(F)=\det(\partial_jF_i)_{i,j<n},$$
--   together with its multilinear-map interface.
--
--   These finite Laurent objects provide the algebraic residue operations used in a coefficientwise proof of formal change of variables and the explicit implicit-root formula. The coefficient ring may itself contain nilpotent parameters or be a truncated parameter ring.
-- source:
--   Guoce Xin, A residue theorem for Malcev–Neumann series, Advances in Applied Mathematics 35 (2005), 271–293; arXiv:math/0409190, formal residue preceding Definition 3.1, pp. 7–8, and Lemmas 3.10–3.12, pp. 10–11, https://arxiv.org/pdf/math/0409190. Finite Laurent-polynomial restriction used to develop the algebraic residue proof of the implicit coefficient identity quoted in Andrews–Garg–Schost arXiv:2602.17904 Lemma 5.9, which supports Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
namespace APSCounting893.Main
/-- Finite Laurent polynomials with integral exponent vectors. -/
abbrev MultivariateLaurent (n : ℕ) (R : Type) [Semiring R]:=AddMonoidAlgebra R (Fin n →₀ ℤ)
/-- The exponent-weighted Euler operator in one coordinate. -/
noncomputable def laurentEulerLinear {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    MultivariateLaurent n R →ₗ[R] MultivariateLaurent n R:=
  (Finsupp.lsum R (fun e : Fin n →₀ ℤ=>(e i : R) •
    (AddMonoidAlgebra.lsingle e : R →ₗ[R] MultivariateLaurent n R))).comp
      (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
/-- Formal partial differentiation: multiply the Euler operator by Xᵢ⁻¹. -/
noncomputable def laurentPartialLinear {R : Type} [CommRing R] {n : ℕ} (i : Fin n) :
    MultivariateLaurent n R →ₗ[R] MultivariateLaurent n R:=
  AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) (1 : R) • laurentEulerLinear i
/-- The exponent of the multivariate residue monomial. -/
noncomputable def laurentResidueExponent (n : ℕ) : Fin n →₀ ℤ:=
  Finsupp.onFinset Finset.univ (fun _=>-1) (by simp)
/-- Extract the coefficient of X₁⁻¹⋯Xₙ⁻¹. -/
noncomputable def laurentResidue {R : Type} [CommRing R] {n : ℕ} :
    MultivariateLaurent n R →ₗ[R] R:=
  (Finsupp.lapply (laurentResidueExponent n)).comp (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
/-- The coordinate vector of formal partial derivatives. -/
noncomputable def laurentGradient {R : Type} [CommRing R] {n : ℕ} :
    MultivariateLaurent n R →ₗ[R] (Fin n → MultivariateLaurent n R):=
  LinearMap.pi (fun j=>laurentPartialLinear j)
/-- The Jacobian determinant bundled as a multilinear map. -/
noncomputable def laurentJacobianMultilinear {R : Type} [CommRing R] {n : ℕ} :
    MultilinearMap R (fun _ : Fin n=>MultivariateLaurent n R) (MultivariateLaurent n R):=
  (Matrix.detRowAlternating.toMultilinearMap.restrictScalars R).compLinearMap
    (fun _=>laurentGradient)
/-- The determinant of the actual formal partial derivative matrix. -/
noncomputable def laurentJacobian {R : Type} [CommRing R] {n : ℕ}
    (F : Fin n → MultivariateLaurent n R) : MultivariateLaurent n R:=
  (Matrix.of (fun i j=>laurentPartialLinear j (F i))).det
/-- The Jacobian followed by formal residue extraction. -/
noncomputable def laurentJacobianResidueMultilinear {R : Type} [CommRing R] {n : ℕ} :
    MultilinearMap R (fun _ : Fin n=>MultivariateLaurent n R) R:=
  laurentResidue.compMultilinearMap laurentJacobianMultilinear
end APSCounting893.Main


