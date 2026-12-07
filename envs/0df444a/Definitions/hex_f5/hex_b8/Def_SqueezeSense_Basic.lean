-- Prove2me | Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
-- name    : SqueezeSense_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:46.685346+00:00
-- url     : https://prove2.me/theorems/f5b88048-ba77-5877-8415-97bc5d5a847d
-- title:
--   Phase-space vectors, the isotropic Gaussian density, rotations and averages over bit strings
-- statement:
--   Basic notation shared by the whole mission.
--
--   1. **Phase space.** A single bosonic mode with quadratures $\hat x,\hat p$, $[\hat x,\hat p]=i$, is described at the Gaussian level by a first moment $\mu\in\mathbb R^2$ and a covariance matrix $V$; the vacuum has $V=\mathbb 1$. Vectors of $\mathbb R^2$ are written $(x,p)$.
--   2. **Rotations and squeezed covariances.** $O_\theta=\begin{pmatrix}\cos\theta&-\sin\theta\\ \sin\theta&\cos\theta\end{pmatrix}$ (B25), and a single-mode Gaussian state with mean photon number $\nu\ge0$, angle $\theta$ and squeezing $w\ge1$ has covariance
--   $$V=(2\nu+1)\,O_\theta\,\mathrm{diag}(w^{-2},w^{2})\,O_\theta^{\mathsf T}\qquad\text{(B31)}.$$
--   Its squeezing (Definition 3) is $w$.
--   3. **Gaussian density.** For $\mu\in\mathbb R^2$ and $v>0$, $g_2(\mu,v)(y)=(2\pi v)^{-1}e^{-\|y-\mu\|^2/(2v)}$ is the density of $\mathcal N[\mu,v\mathbb 1_2]$ (C4).
--   4. **Coins.** Internal randomness of a learner is a uniform sample of $[0,1]^2$, with density $\mathbf 1_{[0,1]^2}$.
--   5. **Bit strings.** For $x,s\in\{0,1\}^T$: $x\cdot s=\sum_i x_is_i$, its parity, the Walsh sign $(-1)^{x\cdot s}$, the Hamming weight $|s|$, the zero string, and the averages $\mathbb E_{s\neq0}$ (uniform over the $2^T-1$ non-zero strings) and $\mathbb E_{\xi\in\{0,1\}^t}$.
--   6. $\lvert a-b\rvert$ for extended non-negative reals is $(a-b)+(b-a)$ with truncated subtraction.
--
--   These objects are used in every statement of the mission.
--
--   **Formalization Note** Vectors of $\mathbb R^2$ are `EuclideanSpace ℝ (Fin 2)`; averages are explicit sums divided by the number of terms.
-- source:
--   arXiv:2609.38678v1, App. B (Eqs. (B25), (B31), (B35)), App. C (Eq. (C4)), App. H (Eqs. (H61), (H76)), pp. 20-28, 65, 70

import Mathlib

/-!
# Basic notation for the squeezing-separation mission

Phase-space vectors of a single bosonic mode, the isotropic two-dimensional Gaussian density,
the uniform density of a coin outcome, rotation matrices, Boolean strings, and a few averages
over finite sets, following Appendices B, C and H of Mele–Meister–Zhao–Chen–Huang,
*Exponential separation in sensing continuous signals via squeezing* (arXiv:2609.38678v1).
-/

namespace SqueezeSense

open MeasureTheory

/-- Real two-dimensional (phase-space / outcome) vectors. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The vector `(x, p) ∈ ℝ²`. -/
noncomputable def vec2 (x p : ℝ) : E2 := WithLp.toLp 2 ![x, p]

/-- The isotropic two-dimensional Gaussian density `N[μ, v·1₂](y)` with mean `μ` and covariance
`v·1₂` (for `v > 0`): `(2π v)⁻¹ exp(-‖y - μ‖² / (2v))`. -/
noncomputable def g2 (μ : E2) (v : ℝ) (y : E2) : ℝ :=
  (2 * Real.pi * v)⁻¹ * Real.exp (-(‖y - μ‖ ^ 2) / (2 * v))

/-- The density of a coin outcome: the indicator of the unit square `[0,1]²` (the uniform law on
the unit square, used for the learner's internal randomness). -/
noncomputable def coinDens (y : E2) : ℝ :=
  if (0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1) then 1 else 0

/-- The uniform probability law on the unit square `[0,1]² ⊆ ℝ²` (a coin outcome). -/
noncomputable def coinLaw : Measure E2 :=
  (volume : Measure E2).restrict {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}

/-- The `2 × 2` rotation matrix `O_θ = [[cos θ, -sin θ], [sin θ, cos θ]]` (Eq. (B25)). -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The covariance matrix `(2ν+1) O_θ diag(w⁻², w²) O_θᵀ` of a single-mode Gaussian state with
mean photon number `ν`, rotation angle `θ` and squeezing `w` (Eq. (B31); vacuum covariance `1`). -/
noncomputable def covOf (ν θ w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * ν + 1) • (rot θ * !![w⁻¹ ^ 2, 0; 0, w ^ 2] * (rot θ).transpose)

/-- The real value `1` or `0` of a bit. -/
def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The sign `(-1)^b` of a bit. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The inner product `x · s` of two bit strings, as a natural number (its parity is `x · s mod 2`). -/
def dotNat {T : ℕ} (x s : Fin T → Bool) : ℕ := (Finset.univ.filter fun i => x i && s i).card

/-- The `𝔽₂` inner product `x · s mod 2`, as a Boolean (`true` = odd). -/
def dotOdd {T : ℕ} (x s : Fin T → Bool) : Bool := dotNat x s % 2 == 1

/-- The Walsh character `(-1)^{x · s}`. -/
def walshSign {T : ℕ} (x s : Fin T → Bool) : ℝ := if dotOdd x s then -1 else 1

/-- The Hamming weight `|s|` of a bit string. -/
def hw {T : ℕ} (s : Fin T → Bool) : ℕ := (Finset.univ.filter fun i => s i).card

/-- The all-zero bit string. -/
def zeroStr (T : ℕ) : Fin T → Bool := fun _ => false

/-- The non-zero bit strings `{0,1}^T ∖ {0}`. -/
def nonzeroStrs (T : ℕ) : Finset (Fin T → Bool) := Finset.univ.filter fun s => s ≠ zeroStr T

/-- `E_{s ∈ {0,1}^T, s ≠ 0} X(s)` in `ℝ≥0∞`: the uniform average over the `2^T - 1` non-zero
strings. -/
noncomputable def avgNonzero {T : ℕ} (X : (Fin T → Bool) → ENNReal) : ENNReal :=
  (∑ s ∈ nonzeroStrs T, X s) / ((2 : ENNReal) ^ T - 1)

/-- `E_{s ∈ {0,1}^T, s ≠ 0} X(s)` in `ℝ`. -/
noncomputable def avgNonzeroR {T : ℕ} (X : (Fin T → Bool) → ℝ) : ℝ :=
  (∑ s ∈ nonzeroStrs T, X s) / ((2 : ℝ) ^ T - 1)

/-- The uniform average `E_{ξ ∈ {0,1}^t} X(ξ)` in `ℝ`. -/
noncomputable def avgAll {t : ℕ} (X : (Fin t → Bool) → ℝ) : ℝ :=
  (∑ ξ, X ξ) / (2 : ℝ) ^ t

/-- `|a - b|` for extended non-negative reals: `(a - b) + (b - a)` (truncated subtraction). -/
noncomputable def ediff (a b : ENNReal) : ENNReal := (a - b) + (b - a)

end SqueezeSense


