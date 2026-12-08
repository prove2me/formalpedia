-- Prove2me | Definitions.hex_e4.hex_b9.Def_ChanTomoPT_Sec52
-- name    : ChanTomoPT_Sec52
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:09.722664+00:00
-- url     : https://prove2.me/theorems/e4b965ac-cb63-5cf0-9187-ec970306220b
-- title:
--   The Type II construction of Section 5.2 (Eqs. (80)-(83)), $W_0$ of Theorem 5.7, and the operators $F$ of Lemmas 5.6, 5.9
-- statement:
--   $\eta=d_1-r\lfloor d_1/r\rfloor$; $V_0=(\sum_{i\le r(d_2-1)}|g(i)_1\rangle_B|g(i)_2\rangle_{anc}\langle i|_A)\Sigma_\varepsilon$ (Eq. (80)), $V_0'=|d_2\rangle_B\otimes\sum_{i\le\eta}|i+r-\eta\rangle_{anc}\langle i+r(d_2-1)|_A$, $\Delta=|d_2\rangle_B\otimes\sum_{i\le r-\eta}|i\rangle_{anc}\langle i|_A$, $V_{\varepsilon,U}=V_0+V_0'+\varepsilon U\Delta$, $U\in\mathbb U_{r-\eta}$ (Eq. (83)); $W_0=\sqrt{1-\varepsilon^2}\sum_{i\le r-\eta}|i\rangle_{anc}|1\rangle_B\langle i|_A$ (p. 49); $F(U_x,U_y)$ of Lemmas 5.6 and 5.9.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 5.2.1, pp. 44-45; p. 49; Lemmas 5.6, 5.9, pp. 47, 50

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_b6.hex_65.Def_ChanTomoPT_Sec51

open Matrix

namespace ChanTomoPT

/-!
# The Type II construction of Section 5.2.1 (Eqs. (80)–(83)) and `W₀` of Theorem 5.7

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §5.2.1, pp. 44–45 and §5.2.4, p. 49.

Regime (stated as hypotheses): `d2 > 1`, `d1 < r d2 < d1 + r`, (55) `r ≤ d1 d2 / 2`,
`ε ∈ (0, 1/2)`; then `κ = (r d2 − d1)/d1 < 1`, `η = d1 − r⌊d1/r⌋`, `⌊d1/r⌋ = d2 − 1`,
`1 ≤ η ≤ r − 1`, `r − η = r d2 − d1`. Bases are 0-based; `H_X[i : j]` is the span of the basis
vectors `i−1, …, j−1`.
-/

/-- `η = d1 − r⌊d1/r⌋` (p. 44). -/
def eta52 (d1 r : ℕ) : ℕ := d1 - r * (d1 / r)

/-- `V₀ = (∑_{i ≤ r(d2−1)} |g(i)₁⟩_B ⊗ |g(i)₂⟩_anc ⟨i|_A) · Σ_ε`,
`Σ_ε = √(1−ε²) ∑_{i ≤ r−η} |i⟩⟨i|_A + ∑_{r−η < i ≤ r(d2−1)} |i⟩⟨i|_A` (Eq. (80), p. 45), as an
operator on `H_A` vanishing on `H_A[r(d2−1)+1 : d1]`. -/
noncomputable def V0_52 (d1 d2 r : ℕ) (ε : ℝ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if (a : ℕ) < r * (d2 - 1) ∧ rmIdx bc = (a : ℕ) then
    (if (a : ℕ) < r - eta52 d1 r then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1) else 0

/-- `V₀′ = |d2⟩_B ⊗ ∑_{i ≤ η} |i + r − η⟩_anc ⟨i + r(d2−1)|_A` (p. 45), vanishing on
`H_A[1 : r(d2−1)]`. -/
def V0p_52 (d1 d2 r : ℕ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if r * (d2 - 1) ≤ (a : ℕ) ∧ (bc.1 : ℕ) = d2 - 1 ∧
      (bc.2 : ℕ) = (a : ℕ) - r * (d2 - 1) + (r - eta52 d1 r) then 1 else 0

/-- `U Δ` for `Δ = |d2⟩_B ⊗ ∑_{i ≤ r−η} |i⟩_anc⟨i|_A` and `U ∈ U_{r−η}` acting on
`H_B[d2] ⊗ H_anc[1 : r−η]` (p. 45). -/
def UDelta52 (d1 d2 r : ℕ) (U : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if h : (bc.1 : ℕ) = d2 - 1 ∧ (bc.2 : ℕ) < r - eta52 d1 r ∧
      (a : ℕ) < r - eta52 d1 r then U ⟨bc.2, h.2.1⟩ ⟨a, h.2.2⟩ else 0

/-- The isometry `V_{ε,U} = V₀ + V₀′ + ε U Δ`, `U ∈ U_{r−η}` (Eq. (83), p. 45). -/
noncomputable def V52 (d1 d2 r : ℕ) (ε : ℝ)
    (U : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  V0_52 d1 d2 r ε + V0p_52 d1 d2 r + (ε : ℂ) • UDelta52 d1 d2 r U

/-- `W₀ = √(1−ε²) ∑_{i ≤ r−η} |i⟩_anc ⊗ |1⟩_B ⟨i|_A : H_A[1 : r−η] → H_B[1] ⊗ H_anc[1 : r−η]`
(proof of Theorem 5.7, p. 49), as an operator on `H_A` vanishing on `H_A[r−η+1 : d1]`. -/
noncomputable def W0_52 (d1 d2 r : ℕ) (ε : ℝ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if (bc.1 : ℕ) = 0 ∧ (bc.2 : ℕ) = a ∧ (a : ℕ) < r - eta52 d1 r then
    (Real.sqrt (1 - ε ^ 2) : ℂ) else 0

/-- `F(U_x, U_y) = (1/d1) tr_anc(|V̂₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))`, `V̂₀ = V₀ + V₀′` (Lemma 5.6,
p. 47; Lemma 5.5, Eq. (84)). -/
noncomputable def F56 (d1 d2 r : ℕ) (ε : ℝ)
    (Ux Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ :=
  ((1 / (d1 : ℝ) : ℝ) : ℂ) •
    trAncDiff (V0_52 d1 d2 r ε + V0p_52 d1 d2 r) (UDelta52 d1 d2 r Ux) (UDelta52 d1 d2 r Uy)

/-- `F(U_x, U_y) = (1/(r−η)) tr_anc(|W₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))` (Lemma 5.9, p. 50; Lemma 5.8,
Eq. (100)). -/
noncomputable def F59 (d1 d2 r : ℕ) (ε : ℝ)
    (Ux Uy : Matrix (Fin (r - eta52 d1 r)) (Fin (r - eta52 d1 r)) ℂ) :
    Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ :=
  ((1 / ((r - eta52 d1 r : ℕ) : ℝ) : ℝ) : ℂ) •
    trAncDiff (W0_52 d1 d2 r ε) (UDelta52 d1 d2 r Ux) (UDelta52 d1 d2 r Uy)

end ChanTomoPT


