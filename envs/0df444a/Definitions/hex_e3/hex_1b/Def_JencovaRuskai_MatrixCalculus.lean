-- Prove2me | Definitions.hex_e3.hex_1b.Def_JencovaRuskai_MatrixCalculus
-- name    : JencovaRuskai_MatrixCalculus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:02.101269+00:00
-- url     : https://prove2.me/theorems/e31be647-5eb6-52f1-9335-8c36804aed0a
-- title:
--   Matrix functions on the support, $L_A$, $R_B$, $\Delta_{AB}=L_AR_B^{-1}$, resolvents, the form $\operatorname{Tr}X^*(L_A+tR_B)^{-1}(X)$ and $H(A,B)$
-- statement:
--   Section 1.2 (pp. 3-4) of the paper, for $M_d$ the $d\times d$ complex matrices.
--
--   * Matrix functions of a Hermitian matrix by the spectral theorem (continuous functional calculus): $A^q$, $\log A$, the generalized inverse $D^{-1}$, and the support projection $P_{(\ker B)^\perp}$. On a positive semidefinite matrix the conventions $0^q=0$ ($q\ne0$), $\log 0=0$, $0^{-1}=0$ put each function on the support $(\ker A)^\perp$, as in Section 1.2 ("$D^{-1}$ the generalized inverse", Eq. (4)). On positive definite matrices they are the usual power, logarithm and inverse.
--   * Imaginary powers $A^{is}=\exp(is\log A)$ on $(\ker A)^\perp$ and $0$ on $\ker A$ (so $A^{i0}=P_{(\ker A)^\perp}$), the convention under which Theorem 10 (c) is stated for semidefinite matrices.
--   * $\ker B\subseteq\ker A$ as an inclusion of kernels.
--   * Left and right multiplication $L_A(X)=AX$, $R_B(X)=XB$ on $M_d$, and Araki's relative modular operator $\Delta_{AB}=L_AR_B^{-1}$, $X\mapsto AXB^{-1}$ ($B$ positive definite).
--   * The resolvent $(\Delta_{AB}+tI)^{-1}(K)$, the inverse of the linear map $\Delta_{AB}+tI$ of $M_d$ applied to $K$ (invertible for $A,B$ positive definite and $t>0$).
--   * The Schwarz form $\operatorname{Tr}X^*(L_A+tR_B)^{-1}(X)$ of Appendix A (real part; $L_A+tR_B$ is invertible for $A,B$ positive definite, $t\ge0$).
--   * The relative entropy $H(A,B)=\operatorname{Tr}A(\log A-\log B)$, Eq. (8) (real part).
--
--   **Formalization Note** Matrices are `Matrix n n ℂ` for a finite index type. Functions are `cfc` with a real function; inverses of linear maps of $M_d$ are `Ring.inverse` in `Module.End ℂ (Matrix n n ℂ)`, used only where the map is invertible.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Section 1.2, Eqs. (3)-(4), (8), pp. 3-5

import Mathlib

set_option autoImplicit false

/-!
# Matrix functional calculus, multiplication maps and the relative modular operator

Jenčová and Ruskai, *A Unified Treatment of Convexity of Relative Entropy and Related Trace
Functions, with Conditions for Equality*, arXiv:0903.2895v4, Section 1.2 (pp. 3-4) and
Sections 2.1, 3.2 (pp. 4-5, 12).

`M_d` is `Matrix n n ℂ` for a finite index type `n` (`d = card n`). Matrix functions of a
Hermitian matrix are Mathlib's continuous functional calculus `cfc` with a real function; on a
positive semidefinite matrix the conventions `0 ^ q = 0` (`q ≠ 0`), `log 0 = 0` and `0⁻¹ = 0`
of `Real.rpow`, `Real.log` and `Inv` make `cfc` act on the support only, which is the paper's
convention of Section 1.2 (generalized inverse, functions on `(ker B)⊥`). On a positive definite
matrix they are the ordinary matrix power, logarithm and inverse.
-/

noncomputable section

namespace JencovaRuskai

open Matrix

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix power `A ^ q := cfc (x ↦ x ^ q) A` (real power, `Real.rpow`). For positive
definite `A` this is the usual power; for positive semidefinite `A` it is the power on
`(ker A)⊥` and `0` on `ker A` when `q ≠ 0` (Section 1.2, p. 4). `A ^ 0 = I`. -/
def mpow (A : Matrix n n ℂ) (q : ℝ) : Matrix n n ℂ := cfc (fun x : ℝ => x ^ q) A

/-- The matrix logarithm `log A := cfc Real.log A` (natural logarithm); on a positive
semidefinite `A` it is `log` on `(ker A)⊥` and `0` on `ker A`. -/
def mlog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

/-- The generalized (Moore-Penrose) inverse `D⁻¹` of a positive semidefinite `D` (Section 1.2,
Eq. (4), p. 4): `cfc (x ↦ x⁻¹) D` with `0⁻¹ = 0`. For positive definite `D` it is `D⁻¹`. -/
def ginv (D : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x⁻¹) D

/-- The projection `P_{(ker B)⊥}` onto the support of a positive semidefinite `B`
(Section 1.2, p. 4). -/
def suppProj (B : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) B

/-- The imaginary power `A ^ {is} := exp(is log A)` on the support of a positive semidefinite
`A` and `0` on `ker A` (the support convention used in Theorems 8 and 10; for positive definite
`A` it is `exp(is log A)`, and `A ^ {i·0} = P_{(ker A)⊥}`). Written as
`cos(s log A) + i sin(s log A)` with both real functions set to `0` at `x = 0`. -/
def ipow (A : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else Real.cos (s * Real.log x)) A +
    Complex.I • cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else Real.sin (s * Real.log x)) A

/-- `ker B ⊆ ker A` for square matrices acting on `ℂⁿ`. -/
def KerLE (B A : Matrix n n ℂ) : Prop :=
  LinearMap.ker (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A)

/-- Left multiplication `L_A(X) = AX` on `M_d` (Section 1.2, p. 3). -/
def lmul (A : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) := LinearMap.mulLeft ℂ A

/-- Right multiplication `R_B(X) = XB` on `M_d` (Section 1.2, p. 3). -/
def rmul (B : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) := LinearMap.mulRight ℂ B

/-- Araki's relative modular operator `∆_{AB} = L_A R_B⁻¹ : X ↦ A X B⁻¹` on `M_d`
(Section 1.2, p. 3), for `B` positive definite (`R_B⁻¹ = R_{B⁻¹}`, property (b), p. 4). -/
def relModular (A B : Matrix n n ℂ) : Module.End ℂ (Matrix n n ℂ) := lmul A * rmul B⁻¹

/-- The resolvent `(∆_{AB} + tI)⁻¹` applied to `K` (Eq. (37b), Theorem 8 (c)). `Ring.inverse`
is the inverse in the ring of linear maps of `M_d`; for `A, B` positive definite and `t > 0`
the map `∆_{AB} + tI` is invertible (`∆_{AB}` has positive spectrum), so no junk value occurs
in the paper's setting. -/
def resolvent (A B : Matrix n n ℂ) (t : ℝ) (K : Matrix n n ℂ) : Matrix n n ℂ :=
  Ring.inverse (relModular A B + (t : ℂ) • (1 : Module.End ℂ (Matrix n n ℂ))) K

/-- `Tr X* (L_A + t R_B)⁻¹ (X)` (Appendix A, p. 22), real part. For `A, B` positive definite and
`t ≥ 0` the map `L_A + t R_B` is invertible. -/
def schwarzForm (A B X : Matrix n n ℂ) (t : ℝ) : ℝ :=
  (Matrix.trace (Xᴴ * Ring.inverse (lmul A + (t : ℂ) • rmul B) X)).re

/-- The relative entropy `H(A, B) = Tr A (log A − log B)` (Eq. (8), p. 5), real part. -/
def relEntropy (A B : Matrix n n ℂ) : ℝ := (Matrix.trace (A * (mlog A - mlog B))).re

end JencovaRuskai


