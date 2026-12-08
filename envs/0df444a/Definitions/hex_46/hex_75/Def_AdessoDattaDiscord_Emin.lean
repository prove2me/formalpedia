-- Prove2me | Definitions.hex_46.hex_75.Def_AdessoDattaDiscord_Emin
-- name    : AdessoDattaDiscord_Emin
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:42.027802+00:00
-- url     : https://prove2.me/theorems/4675c9ff-8d2b-5b64-b7e7-5a8db334be5c
-- title:
--   The closed formula $E^{\min}(A,B,C,D)$ of Eq. (4) and the standard-form objective $E(\lambda,\theta)$
-- statement:
--   1. $E^{\min}(A,B,C,D)$ is Eq. (4): $\dfrac{2C^2+(-1+B)(-A+D)+2|C|\sqrt{C^2+(-1+B)(-A+D)}}{(-1+B)^2}$ if $(D-AB)^2\le(1+B)C^2(A+D)$, and $\dfrac{AB-C^2+D-\sqrt{C^4+(-AB+D)^2-2C^2(AB+D)}}{2B}$ otherwise; at $B=1$, where the first branch is $0/0$, its value is $A$.
--   2. $R(\theta)=\begin{pmatrix}\cos\theta&\sin\theta\\-\sin\theta&\cos\theta\end{pmatrix}$ and the pure seed $\sigma_0=R(\theta)\,\mathrm{diag}\{\lambda,1/\lambda\}\,R^T(\theta)$.
--   3. $E(\lambda,\theta)=\big[2a^2(b+\lambda)(1+b\lambda)-a(c^2+d^2)(2b\lambda+\lambda^2+1)+a(c^2-d^2)(\lambda^2-1)\cos2\theta+2c^2d^2\lambda\big]/\big[2(b+\lambda)(1+b\lambda)\big]$.
--   4. $\lambda_2=\big[ab(d^2-c^2)+c|d|\sqrt{(a-ab^2+bc^2)(a-ab^2+bd^2)}\big]/\big[ab^2c^2-(a+bc^2)d^2\big]$, with the value $1$ when $d=\pm c$.
--   5. $\delta=-ac^2+b(ab-c^2)d^2$.
-- source:
--   G. Adesso, A. Datta, Quantum versus classical correlations in Gaussian states, arXiv:1003.4979v2, Eq. (4), p. 2; Minimization of det ε in standard form (p. 2)

import Mathlib
import Definitions.hex_c3.hex_24.Def_AdessoDattaDiscord_CovarianceMatrix

/-!
# The closed formula `E^min` of Eq. (4) and the standard-form objective `E(λ, θ)`

Adesso, Datta, arXiv:1003.4979v2, p. 2.

* `Emin A B C D`: Eq. (4) as printed for `B ≠ 1`; at `B = 1` (where the first branch reads `0/0`)
  the value `A` (boundary convention: a physical CM with `B = 1` has `γ = 0`, and then
  `ε = α`). `EminCM σ` evaluates it on the invariants of `σ`.
* `seedRot θ = R(θ) = (cos θ  sin θ; −sin θ  cos θ)`, `squeezedSeed l θ = R(θ) diag{l, 1/l} Rᵀ(θ)`.
* `Estd a b c d l θ = E(λ, θ)` (the displayed rational function, `λ = l`).
* `lambda2 a b c d = λ₂` (displayed); at `d = ±c`, where the root of `∂_λE = 0` is the heterodyne
  point `λ = 1`, the value `1` (boundary convention).
* `deltaStd a b c d = δ = −a c² + b(ab − c²) d²` (the page's `c₁, c₂` are the standard-form `c, d`).
-/

noncomputable section

namespace AdessoDattaDiscord

open Matrix

/-- `E^min` of Eq. (4); value `A` at `B = 1`. -/
def Emin (A B C D : ℝ) : ℝ :=
  if B = 1 then A
  else if (D - A * B) ^ 2 ≤ (1 + B) * C ^ 2 * (A + D) then
    (2 * C ^ 2 + (-1 + B) * (-A + D) + 2 * |C| * Real.sqrt (C ^ 2 + (-1 + B) * (-A + D))) /
      (-1 + B) ^ 2
  else
    (A * B - C ^ 2 + D - Real.sqrt (C ^ 4 + (-A * B + D) ^ 2 - 2 * C ^ 2 * (A * B + D))) / (2 * B)

/-- `E^min` evaluated on the symplectic invariants of a two-mode CM. -/
def EminCM (σ : CM 2) : ℝ := Emin (invA σ) (invB σ) (invC σ) (invD σ)

/-- `R(θ) = (cos θ  sin θ; −sin θ  cos θ)`. -/
def seedRot (θ : ℝ) : CM1 := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- The pure seed `σ₀ = R(θ) diag{λ, 1/λ} Rᵀ(θ)` (a rotated squeezed state). -/
def squeezedSeed (l θ : ℝ) : CM1 := seedRot θ * Matrix.diagonal ![l, l⁻¹] * (seedRot θ)ᵀ

/-- `E(λ, θ) = det ε` for the standard form `std a b c d` and the seed `squeezedSeed λ θ`. -/
def Estd (a b c d l θ : ℝ) : ℝ :=
  (2 * a ^ 2 * (b + l) * (1 + b * l) - a * (c ^ 2 + d ^ 2) * (2 * b * l + l ^ 2 + 1) +
      a * (c ^ 2 - d ^ 2) * (l ^ 2 - 1) * Real.cos (2 * θ) + 2 * c ^ 2 * d ^ 2 * l) /
    (2 * (b + l) * (1 + b * l))

/-- `λ₂`, the non-negative-candidate root of `∂_λE(λ, 0) = 0`; `1` when `d = ±c`. -/
def lambda2 (a b c d : ℝ) : ℝ :=
  if d ^ 2 = c ^ 2 then 1
  else (a * b * (d ^ 2 - c ^ 2) +
      c * |d| * Real.sqrt ((a - a * b ^ 2 + b * c ^ 2) * (a - a * b ^ 2 + b * d ^ 2))) /
    (a * b ^ 2 * c ^ 2 - (a + b * c ^ 2) * d ^ 2)

/-- `δ = −a c² + b(ab − c²) d²`. -/
def deltaStd (a b c d : ℝ) : ℝ := -a * c ^ 2 + b * (a * b - c ^ 2) * d ^ 2

end AdessoDattaDiscord


