-- Prove2me | Definitions.hex_be.hex_e9.Def_AdiabaticQPE_TwoLevel
-- name    : AdiabaticQPE_TwoLevel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:33.120414+00:00
-- url     : https://prove2.me/theorems/bee96a10-3816-5d31-b202-2099c8a5acaf
-- title:
--   Two-level comparator $h_\Delta$, Roland–Cerf coordinate $\Theta_\nu$, stage time and superadiabatic schedule
-- statement:
--   With the Pauli matrices $X=\begin{pmatrix}0&1\\1&0\end{pmatrix}$, $Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$:
--
--   1. the **two-level comparator** $h_\Delta(s)=-(1-s)X+s\Delta Z$ (Eq. (8)), whose gap is $2r_\Delta(s)$ with $r_x(s)=\sqrt{(1-s)^2+s^2x^2}$ (Eq. (9));
--   2. the **Roland–Cerf action coordinate** $\Theta_\nu(s)=\int_0^s dz/r_\nu(z)^2$ (Eq. (12));
--   3. the **stage duration** $T_{\mathrm{stage}}(A)=\tfrac A4\Theta_\nu(1)$ $(=\pi A/(8\nu))$ (Eq. (15));
--   4. the **superadiabatic Roland–Cerf schedule** $s(t)$, defined for $0\le t\le T_{\mathrm{stage}}(A)$ by
--   $$
--   \Theta_\nu(s(t))=\Theta_\nu(1)\,F\!\left(\frac{t}{T_{\mathrm{stage}}(A)}\right)\qquad\text{(16)},
--   $$
--   for a clock $F$; in the normalized time $x=t/T_{\mathrm{stage}}(A)$ this is $S(x)=\Theta_\nu^{-1}(\Theta_\nu(1)F(x))$.
--
--   **Formalization Note** $\Theta_\nu^{-1}$ is the inverse on $[0,1]$ of the strictly increasing $\Theta_\nu$ (definition `invOnUnit`).
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Eqs. (8), (9), (12), (15), (16), pp. 2–3

import Mathlib
import Definitions.hex_3a.hex_14.Def_AdiabaticQPE_Basic
import Definitions.hex_b1.hex_0b.Def_BBPSSW_Distill_pauli

namespace AdiabaticQPE

open BBPSSW.Distill

/-!
# The two-level comparator and the superadiabatic Roland–Cerf schedule

Schmidhuber and Lloyd, arXiv:2605.22770v1, Eqs. (8), (9), (12), (15), (16), pp. 2–3.
Pauli matrices are the published `BBPSSW.Distill.pauli` (`X = [[0,1],[1,0]]`,
`Z = diag(1, −1)`; basis `|0⟩, |1⟩`).
-/

/-- `r_x(s) = √((1 − s)² + s² x²)` (Eq. (9)); half the gap of `h_x(s)`. -/
noncomputable def rGap (x s : ℝ) : ℝ :=
  Real.sqrt ((1 - s) ^ 2 + s ^ 2 * x ^ 2)

/-- **Two-level comparator** `h_Δ(s) = −(1 − s) X + s Δ Z` (Eq. (8)). -/
noncomputable def hDelta (Δ s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-((1 - s : ℝ) : ℂ)) • pauli .x + ((s * Δ : ℝ) : ℂ) • pauli .z

/-- **Roland–Cerf action coordinate** `Θ_ν(s) = ∫₀^s dz / r_ν(z)²` (Eq. (12)). -/
noncomputable def rcAction (ν s : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..s, 1 / rGap ν z ^ 2

/-- **Stage duration** `T_stage(A) = (A/4) Θ_ν(1)` (Eq. (15)); it equals `π A / (8 ν)`. -/
noncomputable def Tstage (ν A : ℝ) : ℝ :=
  A / 4 * rcAction ν 1

/-- The schedule in the normalized time `x = t / T_stage ∈ [0, 1]`:
`S(x) = Θ_ν⁻¹(Θ_ν(1) F(x))`, the unique `s ∈ [0, 1]` with `Θ_ν(s) = Θ_ν(1) F(x)`. -/
noncomputable def schedX (ν : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  invOnUnit (rcAction ν) (rcAction ν 1 * F x)

/-- **Superadiabatic Roland–Cerf schedule** (Eq. (16)): `s(t)` is defined by
`Θ_ν(s(t)) = Θ_ν(1) F(t / T_stage(A))` for `0 ≤ t ≤ T_stage(A)`. -/
noncomputable def rcSchedule (ν : ℝ) (F : ℝ → ℝ) (A t : ℝ) : ℝ :=
  schedX ν F (t / Tstage ν A)

end AdiabaticQPE


