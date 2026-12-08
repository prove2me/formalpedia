-- Prove2me | Definitions.hex_0f.hex_57.Def_ExpProductFormula_Products
-- name    : ExpProductFormula_Products
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:10.964721+00:00
-- url     : https://prove2.me/theorems/0f57f769-eb9d-5338-b329-d8dbc1972b4b
-- title:
--   Alternating exponential products, the six-factor product (112), q, r, s (118)–(120), the order conditions (124)–(128) and Ruth's coefficients (129)
-- statement:
--   Definitions of Eqs. (3), (23) and Sect. 5.5 (pp. 1, 4, 15–16): the alternating product $e^{c_1A}e^{c_2B}e^{c_3A}\cdots$ of a list of scalars (factor $j$, counted from $0$, is $\exp(c_jA)$ for even $j$ and $\exp(c_jB)$ for odd $j$); the six-factor product $e^{p_1xA}e^{p_2xB}e^{p_3xA}e^{p_4xB}e^{p_5xA}e^{p_6xB}$ of (112) with $p_i$ = `p (i-1)`; the polynomials $q=p_2p_3+p_2p_5+p_4p_5$, $r=p_1p_2p_3+p_1p_2p_5+p_1p_4p_5+p_3p_4p_5$, $s=p_2p_3p_4+p_2p_3p_6+p_2p_5p_6+p_4p_5p_6$ of (118)–(120) over any commutative ring; the simultaneous equations (124)–(128) $p_1+p_3+p_5=1$, $p_2+p_4+p_6=1$, $2q=1$, $6r=1$, $6s=1$; Ruth's coefficients $(7/24,2/3,3/4,-2/3,-1/24,1)$ (129).
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eqs. (3), (23), (112), (118)–(120), (124)–(129), pp. 1, 4, 15–16

import Mathlib

set_option autoImplicit false

/-!
# General exponential products and the order conditions of Ruth's formula

Hatano and Suzuki, arXiv:math-ph/0506007v1, Eqs. (3) and (23) (pp. 1, 4) and Sect. 5.5,
Eqs. (112), (116)–(120), (124)–(129) (pp. 15–16).
-/

noncomputable section

namespace ExpProductFormula

open NormedSpace

/-- The alternating exponential product `e^{c₁A} e^{c₂B} e^{c₃A} e^{c₄B} ⋯` of Eqs. (3) and (23):
the `j`-th factor (counting from `0`, leftmost first) is `exp (c_j • A)` for even `j` and
`exp (c_j • B)` for odd `j`. -/
def altExpProd {𝕜 𝔸 : Type*} [RCLike 𝕜] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]
    (A B : 𝔸) (c : List 𝕜) : 𝔸 :=
  (List.ofFn fun j : Fin c.length => exp (c.get j • (if Even (j : ℕ) then A else B))).prod

/-- The six-factor product `e^{p₁xA} e^{p₂xB} e^{p₃xA} e^{p₄xB} e^{p₅xA} e^{p₆xB}` of Eq. (112)
(p. 15). The paper's `p₁, …, p₆` are `p 0, …, p 5`. -/
def sixProd {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (A B : 𝔸) (p : Fin 6 → ℝ) (x : ℝ) : 𝔸 :=
  exp ((p 0 * x) • A) * exp ((p 1 * x) • B) * exp ((p 2 * x) • A) *
    exp ((p 3 * x) • B) * exp ((p 4 * x) • A) * exp ((p 5 * x) • B)

variable {R : Type*} [CommRing R]

/-- `q = p₂p₃ + p₂p₅ + p₄p₅` of Eq. (118) (paper's `pᵢ` is `p (i − 1)`). -/
def qPoly (p : Fin 6 → R) : R := p 1 * p 2 + p 1 * p 4 + p 3 * p 4

/-- `r = p₁p₂p₃ + p₁p₂p₅ + p₁p₄p₅ + p₃p₄p₅` of Eq. (119). -/
def rPoly (p : Fin 6 → R) : R :=
  p 0 * p 1 * p 2 + p 0 * p 1 * p 4 + p 0 * p 3 * p 4 + p 2 * p 3 * p 4

/-- `s = p₂p₃p₄ + p₂p₃p₆ + p₂p₅p₆ + p₄p₅p₆` of Eq. (120). -/
def sPoly (p : Fin 6 → R) : R :=
  p 1 * p 2 * p 3 + p 1 * p 2 * p 5 + p 1 * p 4 * p 5 + p 3 * p 4 * p 5

/-- The simultaneous equations (124)–(128) (p. 16):
`p₁ + p₃ + p₅ = 1`, `p₂ + p₄ + p₆ = 1`, `2q = 1`, `6r = 1`, `6s = 1`. -/
def OrderConditions (p : Fin 6 → R) : Prop :=
  p 0 + p 2 + p 4 = 1 ∧ p 1 + p 3 + p 5 = 1 ∧ 2 * qPoly p = 1 ∧ 6 * rPoly p = 1 ∧
    6 * sPoly p = 1

/-- Ruth's coefficients (129): `(p₁, …, p₆) = (7/24, 2/3, 3/4, −2/3, −1/24, 1)`. -/
def ruthCoeffs : Fin 6 → ℝ := ![7 / 24, 2 / 3, 3 / 4, -2 / 3, -1 / 24, 1]

end ExpProductFormula


