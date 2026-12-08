-- Prove2me | Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop
-- name    : PairwiseQHT_Superop
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:13.736494+00:00
-- url     : https://prove2.me/theorems/acc043c5-21c7-5e90-bf2e-08568b4ca4c9
-- title:
--   Superoperators L_Y, R_Y, Ω_Y, L_X + R_Y, their Moore–Penrose inverse, the harmonic quantity of (14), and α(s) (pp. 3-4)
-- statement:
--   On the operators of a (finite-dimensional) complex Hilbert space, with the Hilbert–Schmidt inner product $\langle X,Y\rangle=\operatorname{Tr}X^\dagger Y$:
--
--   - $L_Y(X)=YX$, $R_Y(X)=XY$, $\Omega_Y=(L_Y+R_Y)/2$ (Proposition 2), and $L_X+R_Y:Z\mapsto XZ+ZY$ (Proposition 3).
--   - The **Moore–Penrose inverse** $T^+$ of a superoperator $T$: the unique $T'$ with $TT'T=T$, $T'TT'=T'$, and $TT'$, $T'T$ self-adjoint for $\langle\cdot,\cdot\rangle$. It equals $T^{-1}$ when $T$ is invertible; in a joint eigenbasis it divides each entry by the corresponding eigenvalue of $T$ when that is nonzero and sends it to $0$ otherwise. It is how $\Omega_Y^{-1}$ and $(L_X+R_Y)^{-1}$ are read when $Y$ (resp. $X$ and $Y$) is singular.
--   - The **harmonic quantity** of Eq. (14): $\langle X^{1/2}Y^{1/2},(L_X+R_Y)^{-1}(X^{1/2}Y^{1/2})\rangle$ (real part).
--   - $\alpha(s)=s^s(1-s)^{1-s}$ (Theorem 4).
--
--   **Formalization Note** The inner product is the published `hilbertSchmidtInner` (Tr S†T). `pinv T` is chosen by the four Penrose equations (unique when it exists; on a finite-dimensional space it always exists), with fallback $0$. Square roots are `CFC.sqrt`; `alpha` uses `Real.rpow`.
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Proposition 2 p. 3, Proposition 3 and Theorem 4 p. 4

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

/-!
Lee–Lami, arXiv:2609.28440v1, pp. 3-4 (Propositions 2, 3) and p. 4 (Theorem 4): the left and
right multiplication superoperators `L_Y`, `R_Y`, `Ω_Y = (L_Y + R_Y)/2`, the Moore–Penrose
inverse of a superoperator with respect to the Hilbert–Schmidt inner product
`⟨X, Y⟩ = Tr X†Y` (published `hilbertSchmidtInner`), the harmonic quantity
`⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩` of Eq. (14), and `α(s) = s^s (1 − s)^{1−s}`.
The superoperator objects are used on finite-dimensional spaces only.
-/

noncomputable section

namespace PairwiseQHT

attribute [local instance] Classical.propDecidable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Left multiplication `L_Y(X) = YX` (p. 3). -/
def leftMul (Y : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := LinearMap.mulLeft ℂ Y

/-- Right multiplication `R_Y(X) = XY` (p. 3). -/
def rightMul (Y : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) := LinearMap.mulRight ℂ Y

/-- `Ω_Y = (L_Y + R_Y)/2` (Proposition 2, p. 3). -/
def omega (Y : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  (1 / 2 : ℂ) • (leftMul Y + rightMul Y)

/-- `L_X + R_Y`, `Z ↦ XZ + ZY` (Proposition 3, p. 4). -/
def sylv (X Y : H →L[ℂ] H) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  leftMul X + rightMul Y

/-- The four Penrose equations for `T'` to be the Moore–Penrose inverse of the superoperator `T`,
adjoints taken for the Hilbert–Schmidt inner product `⟨X, Y⟩ = Tr X†Y`. -/
def IsMoorePenrose (T T' : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  T ∘ₗ T' ∘ₗ T = T ∧ T' ∘ₗ T ∘ₗ T' = T' ∧
  (∀ Z W, hilbertSchmidtInner (T (T' Z)) W = hilbertSchmidtInner Z (T (T' W))) ∧
  (∀ Z W, hilbertSchmidtInner (T' (T Z)) W = hilbertSchmidtInner Z (T' (T W)))

/-- The Moore–Penrose inverse `T⁺` of a superoperator (unique when it exists; it exists on a
finite-dimensional `H`). For an invertible `T` it is `T⁻¹`. In an eigenbasis it divides the
`(j, k)` entry by the eigenvalue of `T` there when that eigenvalue is nonzero, and sends it to `0`
otherwise. -/
def pinv (T : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H)) : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
  if h : ∃ T', IsMoorePenrose T T' then Classical.choose h else 0

/-- The harmonic quantity of Eq. (14):
`⟨X^{1/2}Y^{1/2}, (L_X + R_Y)^{-1}(X^{1/2}Y^{1/2})⟩` (real part), with the inverse on the range
(Moore–Penrose). -/
def harm (X Y : H →L[ℂ] H) : ℝ :=
  (hilbertSchmidtInner (CFC.sqrt X * CFC.sqrt Y)
    (pinv (sylv X Y) (CFC.sqrt X * CFC.sqrt Y))).re

/-- `α(s) = s^s (1 − s)^{1−s}` (Theorem 4, p. 4). -/
def alpha (s : ℝ) : ℝ := s ^ s * (1 - s) ^ (1 - s)

end PairwiseQHT


