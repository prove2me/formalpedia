-- Prove2me | Definitions.hex_b2.hex_a9.Def_ExpProductFormula_Hyper
-- name    : ExpProductFormula_Hyper
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:12.434763+00:00
-- url     : https://prove2.me/theorems/b2a9eb2a-fb7f-5b30-a9fa-0263595c7902
-- title:
--   Hyperoperators L_A, R_A, δ_A, analytic functions by power series, the logarithm near 1, z/(1 − e^{−z}), z/(e^z − 1) and the BCH exponent Φ (Sect. 5)
-- statement:
--   Definitions of Sect. 5 (pp. 11–14) for a normed algebra $\mathbb A$ over $\Bbbk=\mathbb R$ or $\mathbb C$. Hyperoperators are continuous linear maps $\mathbb A\to\mathbb A$, a normed algebra under composition. $L_A D=AD$ (the bare operator $A$ inside a hyperoperator expression), $R_AD=DA$, and the inner derivation $\delta_A=L_A-R_A=[A,\cdot\,]$ (72), so the paper's $A-\delta_A$ is $R_A$. For a unit $u$, $L_u$ and $R_u$ as units of the hyperoperator algebra. An analytic function $f(X)=\sum_n a_nX^n$ (80) is the power series (`tsum`, so the statements assume convergence). The logarithm near $1$ is $\log Y=\sum_{k\ge0}\frac{(-1)^k}{k+1}(Y-1)^{k+1}$; $z/(1-e^{-z})=\sum_n B^+_nz^n/n!$ and $z/(e^z-1)=\sum_nB_nz^n/n!$ (Bernoulli numbers, radius $2\pi$); the Baker–Campbell–Hausdorff exponent $\Phi(x)=\log(e^{xA}e^{xB})$ of (98), meaningful for small $|x|$.
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Sect. 5, Eqs. (70)–(104), pp. 11–14

import Mathlib

set_option autoImplicit false

/-!
# Hyperoperators of the quantum analysis

Hatano and Suzuki, arXiv:math-ph/0506007v1, Sect. 5 (Eqs. (70)–(104), pp. 11–14).

`𝔸` is a normed algebra over `𝕜` (`ℝ` or `ℂ`). A hyperoperator is a continuous `𝕜`-linear map
`𝔸 →L[𝕜] 𝔸`; these form a normed algebra with composition as product, in which `exp` is again
the exponential power series.

* `lmul 𝕜 A` is left multiplication `D ↦ A D` (the paper writes the bare operator `A` inside a
  hyperoperator expression such as `2A − δ_A` or `(A − δ_A)ⁿ`);
* `rmul 𝕜 A` is right multiplication `D ↦ D A`;
* `ad 𝕜 A = lmul 𝕜 A − rmul 𝕜 A` is the inner derivation `δ_A = [A, ·]` of Eq. (72), so the
  paper's `A − δ_A` is `rmul 𝕜 A`.
-/

noncomputable section

namespace ExpProductFormula

open NormedSpace

variable (𝕜 : Type*) {𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- Left multiplication `L_A : D ↦ A D`. -/
def lmul (A : 𝔸) : 𝔸 →L[𝕜] 𝔸 := ContinuousLinearMap.mul 𝕜 𝔸 A

/-- Right multiplication `R_A : D ↦ D A`. -/
def rmul (A : 𝔸) : 𝔸 →L[𝕜] 𝔸 := (ContinuousLinearMap.mul 𝕜 𝔸).flip A

/-- The inner derivation `δ_A = [A, ·]`, `δ_A D = A D − D A` (Eq. (72), p. 11). -/
def ad (A : 𝔸) : 𝔸 →L[𝕜] 𝔸 := lmul 𝕜 A - rmul 𝕜 A

/-- For a unit `u`, left multiplication `L_u` as a unit of the hyperoperator algebra
(inverse `L_{u⁻¹}`). -/
def lmulUnit (u : 𝔸ˣ) : (𝔸 →L[𝕜] 𝔸)ˣ where
  val := lmul 𝕜 (u : 𝔸)
  inv := lmul 𝕜 ((u⁻¹ : 𝔸ˣ) : 𝔸)
  val_inv := by ext X; simp [lmul]
  inv_val := by ext X; simp [lmul]

/-- For a unit `u`, right multiplication `R_u` (the paper's `u − δ_u`) as a unit of the
hyperoperator algebra (inverse `R_{u⁻¹}`). -/
def rmulUnit (u : 𝔸ˣ) : (𝔸 →L[𝕜] 𝔸)ˣ where
  val := rmul 𝕜 (u : 𝔸)
  inv := rmul 𝕜 ((u⁻¹ : 𝔸ˣ) : 𝔸)
  val_inv := by ext X; simp [rmul, mul_assoc]
  inv_val := by ext X; simp [rmul, mul_assoc]

/-- The analytic function `f(X) = ∑ₙ aₙ Xⁿ` of Eq. (80) (p. 12), defined by its power series
(`tsum`, which is `0` when the series is not summable). -/
def powSeries {E : Type*} [NormedRing E] [NormedAlgebra 𝕜 E] (a : ℕ → 𝕜) (X : E) : E :=
  ∑' n : ℕ, a n • X ^ n

/-- The logarithm near `1` by its power series,
`log Y = ∑_{k ≥ 0} ((−1)^k/(k+1)) (Y − 1)^{k+1}` (convergent for `‖Y − 1‖ < 1`). -/
def logOne {E : Type*} [NormedRing E] [NormedAlgebra 𝕜 E] (Y : E) : E :=
  ∑' k : ℕ, ((-1 : 𝕜) ^ k / ((k : 𝕜) + 1)) • (Y - 1) ^ (k + 1)

/-- The power series `z/(1 − e^{−z}) = ∑ₙ B⁺ₙ zⁿ/n!` (`B⁺ₙ = bernoulli' n`, `B⁺₁ = +1/2`),
evaluated at an element `T` of a normed algebra (radius of convergence `2π`). -/
def betaPlus {E : Type*} [NormedRing E] [NormedAlgebra 𝕜 E] (T : E) : E :=
  ∑' n : ℕ, (((bernoulli' n : ℚ) / (n.factorial : ℚ) : ℚ) : 𝕜) • T ^ n

/-- The power series `z/(e^{z} − 1) = ∑ₙ Bₙ zⁿ/n!` (`Bₙ = bernoulli n`, `B₁ = −1/2`),
evaluated at an element `T` of a normed algebra (radius of convergence `2π`). -/
def betaMinus {E : Type*} [NormedRing E] [NormedAlgebra 𝕜 E] (T : E) : E :=
  ∑' n : ℕ, (((bernoulli n : ℚ) / (n.factorial : ℚ) : ℚ) : 𝕜) • T ^ n

/-- The Baker–Campbell–Hausdorff exponent `Φ(x) = log(e^{xA} e^{xB})` of Eq. (98) (p. 14), with
the logarithm `logOne` near `1` (meaningful for small `|x|`). -/
def bchPhi {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (A B : E) (x : ℝ) : E :=
  logOne ℝ (exp (x • A) * exp (x • B))

end ExpProductFormula


