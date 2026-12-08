-- Prove2me | Definitions.hex_94.hex_c2.Def_ChanTomoPT_Sec53
-- name    : ChanTomoPT_Sec53
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:09.555958+00:00
-- url     : https://prove2.me/theorems/94c27a23-7b17-502b-97b0-cdcdb138dff5
-- title:
--   The Type II construction of Section 5.3 (Eqs. (111)-(114)), $W_0$ of Theorem 5.13, and the operators $F$ of Lemmas 5.12, 5.15
-- statement:
--   $\underline\chi=\lfloor d_1/r\rfloor$, $\overline\chi=\lceil d_1/r\rceil$, $\zeta=\min\{\underline\chi,d_2-\overline\chi\}$; $V_0=(\sum_{i\le d_1}|g(i)_1\rangle_B|g(i)_2\rangle_{anc}\langle i|_A)\Sigma_\varepsilon$ with $\Sigma_\varepsilon=\sqrt{1-\varepsilon^2}\sum_{i\le r\zeta}|i\rangle\langle i|+\sum_{i>r\zeta}|i\rangle\langle i|$ (Eq. (111)); $\Delta:H_A[1:r\zeta]\to H_B[\overline\chi+1:d_2]\otimes H_{anc}$ an arbitrary fixed isometry; $V_{\varepsilon,U}=V_0+\varepsilon U\Delta$, $U\in\mathbb U_{r(d_2-\overline\chi)}$ (Eq. (114)); $W_0$ (p. 57); $F(U_x,U_y)$ of Lemmas 5.12, 5.15.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 5.3.1, pp. 52-53; p. 57; Lemmas 5.12, 5.15, pp. 55, 58

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation
import Definitions.hex_b6.hex_65.Def_ChanTomoPT_Sec51

open Matrix

namespace ChanTomoPT

/-!
# The Type II construction of Section 5.3.1 (Eqs. (111)–(114)) and `W₀` of Theorem 5.13

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §5.3.1, pp. 52–53 and §5.3.4, p. 57.

Regime (stated as hypotheses): `d2 > 1`, `d1 + r ≤ r d2`, `r ≤ d1`, (55) `r ≤ d1 d2 / 2`,
`ε ∈ (0, 1/2)`; `χ̲ = ⌊d1/r⌋`, `χ̄ = ⌈d1/r⌉`, `ζ = min{χ̲, d2 − χ̄}`. Bases are 0-based.
`Δ : H_A[1 : rζ] → H_B[χ̄+1 : d2] ⊗ H_anc` is an arbitrary (but fixed) isometry: a matrix with rows
`Fin (d2 − χ̄) × Fin r` (the rows `χ̄, …, d2−1` of `H_B`, and `H_anc`) and columns `Fin (r ζ)`;
the statements quantify over every such isometry. `U ∈ U_{r(d2−χ̄)}` is a unitary on
`H_B[χ̄+1 : d2] ⊗ H_anc`, indexed by `Fin (d2 − χ̄) × Fin r`.
-/

/-- `χ̲ = ⌊d1/r⌋`. -/
def chiLo (d1 r : ℕ) : ℕ := d1 / r

/-- `χ̄ = ⌈d1/r⌉`. -/
def chiHi (d1 r : ℕ) : ℕ := (d1 + r - 1) / r

/-- `ζ = min{χ̲, d2 − χ̄}`. -/
def zeta53 (d1 d2 r : ℕ) : ℕ := min (chiLo d1 r) (d2 - chiHi d1 r)

/-- `V₀ = (∑_{i ≤ d1} |g(i)₁⟩_B ⊗ |g(i)₂⟩_anc ⟨i|_A) · Σ_ε`,
`Σ_ε = √(1−ε²) ∑_{i ≤ rζ} |i⟩⟨i|_A + ∑_{rζ < i ≤ d1} |i⟩⟨i|_A` (Eq. (111), p. 52). -/
noncomputable def V0_53 (d1 d2 r : ℕ) (ε : ℝ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if rmIdx bc = (a : ℕ) then
    (if (a : ℕ) < r * zeta53 d1 d2 r then (Real.sqrt (1 - ε ^ 2) : ℂ) else 1) else 0

/-- `U Δ` as an operator `H_A → H_B ⊗ H_anc`: `Δ` acts on `H_A[1 : rζ]` (and vanishes on the
rest of `H_A`), and `U Δ` lands in `H_B[χ̄+1 : d2] ⊗ H_anc` (p. 53). -/
def UDelta53 (d1 d2 r : ℕ)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ)
    (U : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (d2 - chiHi d1 r) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if h : chiHi d1 r ≤ (bc.1 : ℕ) ∧ (a : ℕ) < r * zeta53 d1 d2 r then
    (U * Δ) (⟨bc.1 - chiHi d1 r, by omega⟩, bc.2) ⟨a, h.2⟩ else 0

/-- The isometry `V_{ε,U} = V₀ + ε U Δ`, `U ∈ U_{r(d2−χ̄)}` (Eq. (114), p. 53). -/
noncomputable def V53 (d1 d2 r : ℕ) (ε : ℝ)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ)
    (U : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (d2 - chiHi d1 r) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  V0_53 d1 d2 r ε + (ε : ℂ) • UDelta53 d1 d2 r Δ U

/-- `W₀ = √(1−ε²) ∑_{i ≤ rζ} |g(i)₁⟩_B ⊗ |g(i)₂⟩_anc ⟨i|_A : H_A[1 : rζ] → H_B[1 : ζ] ⊗ H_anc`
(proof of Theorem 5.13, p. 57), as an operator on `H_A` vanishing on `H_A[rζ+1 : d1]`. -/
noncomputable def W0_53 (d1 d2 r : ℕ) (ε : ℝ) : Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if (a : ℕ) < r * zeta53 d1 d2 r ∧ rmIdx bc = (a : ℕ) then
    (Real.sqrt (1 - ε ^ 2) : ℂ) else 0

/-- `F(U_x, U_y) = (1/d1) tr_anc(|V₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))` (Lemma 5.12, p. 55; Lemma 5.11,
Eq. (115)). -/
noncomputable def F512 (d1 d2 r : ℕ) (ε : ℝ)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ)
    (Ux Uy : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (d2 - chiHi d1 r) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ :=
  ((1 / (d1 : ℝ) : ℝ) : ℂ) •
    trAncDiff (V0_53 d1 d2 r ε) (UDelta53 d1 d2 r Δ Ux) (UDelta53 d1 d2 r Δ Uy)

/-- `F(U_x, U_y) = (1/(rζ)) tr_anc(|W₀⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))` (Lemma 5.15, p. 58; Lemma 5.14,
Eq. (127)). -/
noncomputable def F515 (d1 d2 r : ℕ) (ε : ℝ)
    (Δ : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (r * zeta53 d1 d2 r)) ℂ)
    (Ux Uy : Matrix (Fin (d2 - chiHi d1 r) × Fin r) (Fin (d2 - chiHi d1 r) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ :=
  ((1 / ((r * zeta53 d1 d2 r : ℕ) : ℝ) : ℝ) : ℂ) •
    trAncDiff (W0_53 d1 d2 r ε) (UDelta53 d1 d2 r Δ Ux) (UDelta53 d1 d2 r Δ Uy)

end ChanTomoPT


