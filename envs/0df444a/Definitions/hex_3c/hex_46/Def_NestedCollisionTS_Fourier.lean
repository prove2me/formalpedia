-- Prove2me | Definitions.hex_3c.hex_46.Def_NestedCollisionTS_Fourier
-- name    : NestedCollisionTS_Fourier
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:00:08.529346+00:00
-- url     : https://prove2.me/theorems/3c466855-7360-50a8-bcc5-b9f7cf94cf86
-- title:
--   Appendix B: Walsh-Fourier coefficients on {0,1}^n, the weight W^{>d}, E_θ(x) = e^{iθ|x|}, and the functions f, g of (18)-(19) on {0,1}^40
-- statement:
--   - For $f:\{0,1\}^n\to\mathbb R$ (or $\mathbb C$): $\hat f(S)=2^{-n}\sum_x f(x)\chi_S(x)$ with $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ (`walshCoeff`, `walshCoeffC`), and $W^{>d}[f]=\sum_{|S|>d}\hat f(S)^2$ (`weightAbove`).
--   - $|x|$ is the Hamming weight (`hw`), and $E_\theta(x)=e^{i\theta|x|}$ (`expHw`).
--   - `fB` is $f$ of (18): $+1$ iff $|x|\bmod6\in\{0,1,5\}$. `gB` is $g$ of (19): $+1$ iff $|x|\bmod6\in\{3,4,5\}$.
-- source:
--   Hao, Huang, Liu, On the Need for (Quantum) Memory with Short Outputs, arXiv:2602.23763v3, Appendix B (pp. 69-71), (18)-(19)

import Mathlib

set_option autoImplicit false

/-!
# Appendix B: Walsh-Fourier weights on `{0,1}^n` and the functions `f`, `g` of (18)-(19)

Hao, Huang, Liu, arXiv:2602.23763v3, Appendix B (pp. 69-71).

For `f : {0,1}^n → ℝ` (or `ℂ`), `f(x) = ∑_{S ⊆ [n]} f̂(S) χ_S(x)` with
`χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`, so `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)`; the Fourier weight above
degree `d` is `W^{>d}[f] = ∑_{|S| > d} f̂(S)²` (p. 69). A point of `{0,1}^n` is `x : Fin n → Bool`
and `|x|` its Hamming weight.
-/

namespace NestedCollisionTS

/-- The Hamming weight `|x| = x₁ + ⋯ + x_n`. -/
def hw {n : ℕ} (x : Fin n → Bool) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- The Walsh character `χ_S(x) = (-1)^{∑_{i ∈ S} x_i}`. -/
def walshChar {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℤ :=
  (-1) ^ (S.filter fun i => x i = true).card

/-- The Walsh-Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)` of a complex function. -/
noncomputable def walshCoeffC {n : ℕ} (f : (Fin n → Bool) → ℂ) (S : Finset (Fin n)) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ x, f x * (walshChar S x : ℂ)

/-- The Walsh-Fourier coefficient of a real function. -/
noncomputable def walshCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x, f x * (walshChar S x : ℝ)

/-- `W^{>d}[f] = ∑_{|S| > d} f̂(S)²` (p. 69). -/
noncomputable def weightAbove {n : ℕ} (d : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => d < S.card), walshCoeff f S ^ 2

/-- `E_θ(x) = e^{iθ|x|}` (Lemma B.1). -/
noncomputable def expHw {n : ℕ} (θ : ℝ) (x : Fin n → Bool) : ℂ :=
  Complex.exp (Complex.I * θ * (hw x : ℂ))

/-- `f` of (18) on `{0,1}^40`: `+1` if `|x| mod 6 ∈ {0, 1, 5}`, `-1` if `|x| mod 6 ∈ {2, 3, 4}`. -/
def fB (x : Fin 40 → Bool) : ℝ := if hw x % 6 = 0 ∨ hw x % 6 = 1 ∨ hw x % 6 = 5 then 1 else -1

/-- `g` of (19) on `{0,1}^40`: `+1` if `|x| mod 6 ∈ {3, 4, 5}`, `-1` if `|x| mod 6 ∈ {0, 1, 2}`. -/
def gB (x : Fin 40 → Bool) : ℝ := if hw x % 6 = 3 ∨ hw x % 6 = 4 ∨ hw x % 6 = 5 then 1 else -1

end NestedCollisionTS


