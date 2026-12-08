-- Prove2me | Definitions.hex_21.hex_8a.Def_ChanTomoPT_Sec54
-- name    : ChanTomoPT_Sec54
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:13.540564+00:00
-- url     : https://prove2.me/theorems/218a5b6e-537b-5580-85b8-1157c75d0128
-- title:
--   The Type II construction of Section 5.4 (Eqs. (141)-(142)) and the operator $F$ of Lemma 5.18
-- statement:
--   $\chi=\lceil r/d_1\rceil$; Kraus families $\{K_i\}_{i\le r}$, $K_i:H_A\to H_B[1:\chi]$, with $\sum_iK_i^\dagger K_i=(1-\varepsilon^2)I$ and $|\operatorname{tr}(K_i^\dagger K_j)|\le\frac{2d_1}r1_{i=j}$ (Eq. (141)); $V_0=\sum_i|i\rangle_{anc}\otimes K_i$, $V=V_0/\sqrt{1-\varepsilon^2}$; $\Delta:H_A\to H_B[\chi+1:d_2]\otimes H_{anc}$ an arbitrary fixed isometry; $V_{\varepsilon,U}=V_0+\varepsilon U\Delta$, $U\in\mathbb U_{r(d_2-\chi)}$ (Eq. (142)); $F(U_x,U_y)$ of Lemma 5.18.
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Section 5.4.1, p. 60; Lemma 5.18, p. 62

import Mathlib
import Definitions.hex_a1.hex_81.Def_ChanTomoPT_Dilation

open Matrix

namespace ChanTomoPT

/-!
# The Type II construction of Section 5.4.1 (Eqs. (141)–(142))

Chen, Girardi, Oufkir, Yu, Zhang, arXiv:2604.17369v2, §5.4.1, p. 60.

Regime (stated as hypotheses): `d2 > 1`, `d1 + r ≤ r d2`, `d1 < r`, (55) `r ≤ d1 d2 / 2`,
`ε ∈ (0, 1/2)`; `χ = ⌈r/d1⌉`. Bases are 0-based. The Kraus family `{K_i}_{i ≤ r}`,
`K_i : H_A → H_B[1 : χ]`, is any family satisfying (141) (Lemma 7.5 supplies one); `Δ : H_A →
H_B[χ+1 : d2] ⊗ H_anc` is an arbitrary (but fixed) isometry (rows `Fin (d2 − χ) × Fin r`); the
statements quantify over every such `K` and `Δ`. `U ∈ U_{r(d2−χ)}` is a unitary on
`H_B[χ+1 : d2] ⊗ H_anc`, indexed by `Fin (d2 − χ) × Fin r`.
-/

/-- `χ = ⌈r/d1⌉` (p. 60). -/
def chi54 (d1 r : ℕ) : ℕ := (r + d1 - 1) / d1

/-- Eq. (141): `∑_i K_i† K_i = (1 − ε²) I_{H_A}` and `|tr(K_i† K_j)| ≤ (2 d1 / r) 1_{i=j}`. -/
def IsKraus141 (d1 r χ : ℕ) (ε : ℝ) (K : Fin r → Matrix (Fin χ) (Fin d1) ℂ) : Prop :=
  ∑ i, (K i)ᴴ * K i = ((1 - ε ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d1) (Fin d1) ℂ) ∧
    (∀ i j, i ≠ j → Matrix.trace ((K i)ᴴ * K j) = 0) ∧
    ∀ i, ‖Matrix.trace ((K i)ᴴ * K i)‖ ≤ 2 * (d1 : ℝ) / r

/-- `V₀ = ∑_{i ≤ r} |i⟩_anc ⊗ K_i : H_A → H_B[1 : χ] ⊗ H_anc` (p. 60). -/
def V0_54 {d1 d2 r χ : ℕ} (K : Fin r → Matrix (Fin χ) (Fin d1) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if h : (bc.1 : ℕ) < χ then K bc.2 ⟨bc.1, h⟩ a else 0

/-- The isometry `V` with `V₀ = √(1−ε²) V` (p. 60; Lemma 5.18). -/
noncomputable def Vhat54 {d1 d2 r χ : ℕ} (ε : ℝ) (K : Fin r → Matrix (Fin χ) (Fin d1) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  ((Real.sqrt (1 - ε ^ 2))⁻¹ : ℂ) • V0_54 (d2 := d2) K

/-- `U Δ` as an operator `H_A → H_B ⊗ H_anc` landing in `H_B[χ+1 : d2] ⊗ H_anc` (p. 60). -/
def UDelta54 {d1 d2 r : ℕ} (χ : ℕ) (Δ : Matrix (Fin (d2 - χ) × Fin r) (Fin d1) ℂ)
    (U : Matrix (Fin (d2 - χ) × Fin r) (Fin (d2 - χ) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  Matrix.of fun bc a => if h : χ ≤ (bc.1 : ℕ) then (U * Δ) (⟨bc.1 - χ, by omega⟩, bc.2) a else 0

/-- The isometry `V_{ε,U} = V₀ + ε U Δ`, `U ∈ U_{r(d2−χ)}` (Eq. (142), p. 60). -/
noncomputable def V54 {d1 d2 r χ : ℕ} (ε : ℝ) (K : Fin r → Matrix (Fin χ) (Fin d1) ℂ)
    (Δ : Matrix (Fin (d2 - χ) × Fin r) (Fin d1) ℂ)
    (U : Matrix (Fin (d2 - χ) × Fin r) (Fin (d2 - χ) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin r) (Fin d1) ℂ :=
  V0_54 K + (ε : ℂ) • UDelta54 χ Δ U

/-- `F(U_x, U_y) = (1/d1) tr_anc(|V⟩⟩(⟨⟨U_x Δ| − ⟨⟨U_y Δ|))`, `V = V₀/√(1−ε²)` the isometry of
§5.4.1 (Lemma 5.18, p. 62). -/
noncomputable def F518 {d1 d2 r : ℕ} (ε : ℝ) (K : Fin r → Matrix (Fin (chi54 d1 r)) (Fin d1) ℂ)
    (Δ : Matrix (Fin (d2 - chi54 d1 r) × Fin r) (Fin d1) ℂ)
    (Ux Uy : Matrix (Fin (d2 - chi54 d1 r) × Fin r) (Fin (d2 - chi54 d1 r) × Fin r) ℂ) :
    Matrix (Fin d2 × Fin d1) (Fin d2 × Fin d1) ℂ :=
  ((1 / (d1 : ℝ) : ℝ) : ℂ) •
    trAncDiff (Vhat54 (d2 := d2) ε K) (UDelta54 (chi54 d1 r) Δ Ux) (UDelta54 (chi54 d1 r) Δ Uy)

end ChanTomoPT


