-- Prove2me | Definitions.hex_c0.hex_d6.Def_ExpProductFormula_Splitting
-- name    : ExpProductFormula_Splitting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:10.524429+00:00
-- url     : https://prove2.me/theorems/c0d62018-c83e-50a3-91c5-77e8d0e5309c
-- title:
--   Symmetric approximant S₂, triple-jump S, fractal decomposition S₄, S₆, S₈, S_{2k}, coefficients s, s₂, s₄, s₆, s_{2k}, three-part S₂ (Sect. 3, Eqs. (37)–(49), (62))
-- statement:
--   Definitions of Sect. 3 (pp. 7–8) and Eq. (62) (p. 10) for $A,B,C$ in a real normed algebra and real $x$, with $\exp$ the exponential power series: the commutator $[X,Y]=XY-YX$; $S_2(x)=e^{(x/2)A}e^{xB}e^{(x/2)A}$ (37); $R_3=-\tfrac1{24}[A,[A,B]]+\tfrac1{12}[B,[B,A]]$, the $x^3$ coefficient of the exponent of $S_2$; the triple-jump product $S(x)=S_2(sx)S_2((1-2s)x)S_2(sx)$ for real $s$ (39) and $s=1/(2-\sqrt[3]2)$ (42); $s_2=1/(4-\sqrt[3]4)$ (45), $s_4=1/(4-\sqrt[5]4)$ (47), $s_6=1/(4-\sqrt[7]4)$ (49) (real roots, as `Real.rpow` of the positive base); $S_4(x)=S_2(s_2x)^2S_2((1-4s_2)x)S_2(s_2x)^2$ (43), $S_6$ (46) and $S_8$ (48) by the same recursion; the general fractal decomposition `fractalS A B k` $=S_{2k}$ with $S_2$ at $k=1$ and $S_{2k+2}(x)=S_{2k}(s_{2k}x)^2S_{2k}((1-4s_{2k})x)S_{2k}(s_{2k}x)^2$, $s_{2k}=1/(4-4^{1/(2k+1)})$ (`fractalCoeff k`; the value at $k=0$ is a convention not used by any statement); and the three-part approximant $e^{(x/2)A}e^{(x/2)B}e^{xC}e^{(x/2)B}e^{(x/2)A}$ (62).
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Sect. 3, Eqs. (37)–(49), pp. 7–8; Eq. (62), p. 10

import Mathlib

set_option autoImplicit false

/-!
# Symmetric and fractal exponential product formulas

Hatano and Suzuki, *Finding Exponential Product Formulas of Higher Orders*,
arXiv:math-ph/0506007v1, Sect. 3 (Eqs. (37)–(49), pp. 7–8) and Eq. (62) (p. 10).

The operators `A`, `B` (and `C`) are elements of a real normed algebra `𝔸` (in every theorem of
the mission a complete one: matrices, bounded operators on a Banach space, …), `x : ℝ` is the
expansion parameter and `exp` is `NormedSpace.exp`, the exponential power series.
-/

noncomputable section

namespace ExpProductFormula

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The commutator `[X, Y] = XY − YX`. -/
def comm (X Y : 𝔸) : 𝔸 := X * Y - Y * X

/-- The symmetrized approximant `S₂(x) = e^{(x/2)A} e^{xB} e^{(x/2)A}` of Eq. (37) (p. 7). -/
def S2 (A B : 𝔸) (x : ℝ) : 𝔸 :=
  exp ((x / 2) • A) * exp (x • B) * exp ((x / 2) • A)

/-- The third-order coefficient `R₃ = −(1/24)[A,[A,B]] + (1/12)[B,[B,A]]` of the exponent of
`S₂` in Eq. (37) (the paper names it `R₃` without displaying it; this is its value). -/
def R3 (A B : 𝔸) : 𝔸 :=
  -((1 : ℝ) / 24) • comm A (comm A B) + ((1 : ℝ) / 12) • comm B (comm B A)

/-- The triple-jump product `S(x) = S₂(sx) S₂((1 − 2s)x) S₂(sx)` of Eq. (39) (p. 7), for an
arbitrary real `s`. -/
def tripleS (A B : 𝔸) (s x : ℝ) : 𝔸 :=
  S2 A B (s * x) * S2 A B ((1 - 2 * s) * x) * S2 A B (s * x)

/-- `s = 1/(2 − ∛2)` of Eq. (42) (p. 7). `(2 : ℝ) ^ (1/3 : ℝ)` is the real cube root of `2`. -/
def sTriple : ℝ := 1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- `s₂ = 1/(4 − ∛4)` of Eq. (45) (p. 7). -/
def s2 : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 3))

/-- `s₄ = 1/(4 − ⁵√4)` of Eq. (47) (p. 8). -/
def s4 : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 5))

/-- `s₆ = 1/(4 − ⁷√4)` of Eq. (49) (p. 8). -/
def s6 : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / 7))

/-- The fourth-order approximant `S₄(x) = S₂(s₂x)² S₂((1 − 4s₂)x) S₂(s₂x)²` of Eq. (43) (p. 7). -/
def S4 (A B : 𝔸) (x : ℝ) : 𝔸 :=
  (S2 A B (s2 * x)) ^ 2 * S2 A B ((1 - 4 * s2) * x) * (S2 A B (s2 * x)) ^ 2

/-- The sixth-order approximant `S₆(x) = S₄(s₄x)² S₄((1 − 4s₄)x) S₄(s₄x)²` of Eq. (46) (p. 8). -/
def S6 (A B : 𝔸) (x : ℝ) : 𝔸 :=
  (S4 A B (s4 * x)) ^ 2 * S4 A B ((1 - 4 * s4) * x) * (S4 A B (s4 * x)) ^ 2

/-- The eighth-order approximant `S₈(x) = S₆(s₆x)² S₆((1 − 4s₆)x) S₆(s₆x)²` of Eq. (48) (p. 8). -/
def S8 (A B : 𝔸) (x : ℝ) : 𝔸 :=
  (S6 A B (s6 * x)) ^ 2 * S6 A B ((1 - 4 * s6) * x) * (S6 A B (s6 * x)) ^ 2

/-- The fractal coefficient used to pass from `S_{2k}` to `S_{2k+2}`:
`s_{2k} = 1/(4 − 4^{1/(2k+1)})`, the real root of `4s^{2k+1} + (1 − 4s)^{2k+1} = 0`
(Eqs. (45), (47), (49): `fractalCoeff 1 = s₂`, `fractalCoeff 2 = s₄`, `fractalCoeff 3 = s₆`). -/
def fractalCoeff (k : ℕ) : ℝ := 1 / (4 - (4 : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ) + 1)))

/-- The fractal decomposition (Sect. 3, pp. 7–8): `fractalS A B k` is the paper's `S_{2k}`.
`fractalS A B 1 = S₂` (Eq. (37)) and
`S_{2k+2}(x) = S_{2k}(s_{2k}x)² S_{2k}((1 − 4s_{2k})x) S_{2k}(s_{2k}x)²` with
`s_{2k} = fractalCoeff k`. The value at `k = 0` (the identity) is a convention and is not used
by any statement. -/
def fractalS (A B : 𝔸) : ℕ → ℝ → 𝔸
  | 0, _ => 1
  | 1, x => S2 A B x
  | (k + 2), x =>
      (fractalS A B (k + 1) (fractalCoeff (k + 1) * x)) ^ 2 *
        fractalS A B (k + 1) ((1 - 4 * fractalCoeff (k + 1)) * x) *
        (fractalS A B (k + 1) (fractalCoeff (k + 1) * x)) ^ 2

/-- The symmetric three-part approximant `e^{(x/2)A} e^{(x/2)B} e^{xC} e^{(x/2)B} e^{(x/2)A}` of
Eq. (62) (p. 10). -/
def S2three (A B C : 𝔸) (x : ℝ) : 𝔸 :=
  exp ((x / 2) • A) * exp ((x / 2) • B) * exp (x • C) * exp ((x / 2) • B) * exp ((x / 2) • A)

end ExpProductFormula


