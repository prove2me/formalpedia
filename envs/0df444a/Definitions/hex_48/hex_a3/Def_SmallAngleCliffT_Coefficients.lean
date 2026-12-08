-- Prove2me | Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients
-- name    : SmallAngleCliffT_Coefficients
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:29.087934+00:00
-- url     : https://prove2.me/theorems/48a33bec-d57f-5b16-86b5-3d7f3b3d7665
-- title:
--   LCC coefficients $c_I,c_X,c_Z,c_\times$ (Eqs. (28)–(31)), the small-angle coefficients $p,c_I,c_X,c_Z$ (Eqs. (36)–(40)), the sampling overhead $\lambda$ (Eq. (41)) and $\tan\alpha$ (Eq. (44))
-- statement:
--   Let $\theta\in\mathbb R$.
--
--   1. For a finite family of real numbers $r_i,\varphi_i,c_i$ (the moduli and phases of the top-left entries $u_i=r_ie^{i\varphi_i}$ of unitaries $U_i$, and their coefficients), Eqs. (28)–(31) define
--   $$c_I=\cos^2\theta-\sum_ic_ir_i^2\cos^2\varphi_i,\quad c_X=c_Y=\sum_ic_i\frac{r_i^2-1}2,\quad c_Z=\sin^2\theta-\sum_ic_ir_i^2\sin^2\varphi_i,$$
--   $$c_\times=\sum_ic_i\,\frac{i\,r_i^2\sin2\varphi_i}2-\frac{i\sin2\theta}2\in\mathbb C .$$
--   2. With the under-rotation fixed as the identity and one over-rotation with top-left entry $u=re^{i\varphi}$ (Section V), the quasi-probability of the over-rotation is $p=\dfrac{\sin2\theta}{r^2\sin2\varphi}$ (Eq. (40), the value forced by $c_\times=0$), and
--   $$c_I=\cos^2\theta-pr^2\cos^2\varphi,\quad c_X=c_Y=p\,\frac{r^2-1}2,\quad c_Z=\sin^2\theta-pr^2\sin^2\varphi\qquad(36)\text{–}(38).$$
--   3. The sampling overhead is the sum of all coefficient absolute values, $\lambda=|p|+|c_I|+2|c_X|+|c_Z|$ (Eq. (41)).
--   4. $\tan\alpha:=\dfrac{2/r^2-1-\cos2\varphi}{\sin2\varphi}$ (Eq. (44)).
--
--   These are the coefficients of the quasi-probability method and its sampling cost.
--
--   **Formalization Note** All quantities are real functions of the real parameters $(\theta,r,\varphi)$ (and of the families $r,\varphi,c:\iota\to\mathbb R$ for item 1); $c_\times$ is complex, as printed. $\lambda$ is defined by the absolute-value sum (41), not by the closed form (43). $\tan\alpha$ is the real number given by the first expression of (44); the angle $\alpha$ is not used. Division by zero ($r=0$ or $\sin2\varphi=0$) returns $0$ in Lean; every theorem using these quantities assumes $r>0$ and $0<\varphi<\pi/4$.
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Eqs. (28)-(31), pp. 9-10; Eqs. (36)-(41) and (44), p. 12

import Mathlib

set_option autoImplicit false

/-!
# LCC coefficients: the general ones (Eqs. (28)–(31)) and the small-angle ones (Eqs. (36)–(41))

Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Section IV B 1 (pp. 9–10) and
Section V (p. 12).

For a finite family of unitaries `U_i` with top-left entries `u_i = r_i e^{iφ_i}` and real
coefficients `c_i`, Eqs. (28)–(31) define `c_I`, `c_X = c_Y`, `c_Z` and the cross-term coefficient
`c_×`. With the under-rotation fixed as the identity and one over-rotation `u = r e^{iφ}` of
coefficient `p`, Eqs. (36)–(40) give the small-angle coefficients, `p` being fixed by `c_× = 0`, and
Eq. (41) the sampling overhead `λ = |p| + |c_I| + 2|c_X| + |c_Z|` (the sum of all coefficient
absolute values, `c_X = c_Y` counted twice). All are real functions of the real parameters.
-/

noncomputable section

namespace SmallAngleCliffT

/-- Eq. (28): `c_I = cos²θ − Σ_i c_i r_i² cos²φ_i`. -/
def lccCI {ι : Type*} [Fintype ι] (θ : ℝ) (r φ c : ι → ℝ) : ℝ :=
  Real.cos θ ^ 2 - ∑ i, c i * r i ^ 2 * Real.cos (φ i) ^ 2

/-- Eq. (29): `c_X = c_Y = Σ_i c_i (r_i² − 1)/2`. -/
def lccCX {ι : Type*} [Fintype ι] (r c : ι → ℝ) : ℝ :=
  ∑ i, c i * ((r i ^ 2 - 1) / 2)

/-- Eq. (30): `c_Z = sin²θ − Σ_i c_i r_i² sin²φ_i`. -/
def lccCZ {ι : Type*} [Fintype ι] (θ : ℝ) (r φ c : ι → ℝ) : ℝ :=
  Real.sin θ ^ 2 - ∑ i, c i * r i ^ 2 * Real.sin (φ i) ^ 2

/-- Eq. (31): the cross-term coefficient `c_× = Σ_i c_i i r_i² sin 2φ_i / 2 − i sin 2θ / 2`
(a complex number). -/
def lccCCross {ι : Type*} [Fintype ι] (θ : ℝ) (r φ c : ι → ℝ) : ℂ :=
  (∑ i, (c i : ℂ) * Complex.I * ((r i : ℂ) ^ 2 * (Real.sin (2 * φ i) : ℂ)) / 2) -
    Complex.I * (Real.sin (2 * θ) : ℂ) / 2

/-- Eq. (40): the quasi-probability of the (twirled) over-rotation, `p = sin 2θ / (r² sin 2φ)`. -/
def quasiP (θ r φ : ℝ) : ℝ := Real.sin (2 * θ) / (r ^ 2 * Real.sin (2 * φ))

/-- Eq. (36): `c_I = cos²θ − p r² cos²φ`. -/
def cI (θ r φ : ℝ) : ℝ := Real.cos θ ^ 2 - quasiP θ r φ * r ^ 2 * Real.cos φ ^ 2

/-- Eq. (37): `c_X = c_Y = p (r² − 1)/2`. -/
def cX (θ r φ : ℝ) : ℝ := quasiP θ r φ * ((r ^ 2 - 1) / 2)

/-- Eq. (38): `c_Z = sin²θ − p r² sin²φ`. -/
def cZ (θ r φ : ℝ) : ℝ := Real.sin θ ^ 2 - quasiP θ r φ * r ^ 2 * Real.sin φ ^ 2

/-- Eq. (41): the sampling overhead `λ = |p| + |c_I| + 2|c_X| + |c_Z|` of the small-angle
quasi-probability method (identity under-rotation). -/
def lam (θ r φ : ℝ) : ℝ :=
  |quasiP θ r φ| + |cI θ r φ| + 2 * |cX θ r φ| + |cZ θ r φ|

/-- Eq. (44): `tan α := (2/r² − 1 − cos 2φ)/sin 2φ`, encoded as a real number (the angle `α`
itself is not needed). -/
def tanAlpha (r φ : ℝ) : ℝ := (2 / r ^ 2 - 1 - Real.cos (2 * φ)) / Real.sin (2 * φ)

end SmallAngleCliffT


