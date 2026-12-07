-- Prove2me | Definitions.hex_50.hex_1c.Def_AdiabaticQPE_Comparator
-- name    : AdiabaticQPE_Comparator
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:40.654252+00:00
-- url     : https://prove2.me/theorems/501c1a24-5408-501c-9d8f-6e292d92823f
-- title:
--   Rescaled gap time $z$ and normalized comparator $K_\Delta(z)$ (Eqs. (50)–(51))
-- statement:
--   Fix $\nu>0$, a clock $F$ and a detuning $\Delta\ne0$ with $d=|\Delta|$. The **rescaled gap time** of Eq. (50), $z(t)=\frac1A\int_0^t r_d(s(t'))\,dt'$, written in the normalized time $x=t/T_{\mathrm{stage}}(A)$, is
--   $$
--   z(x)=\frac{\Theta_\nu(1)}{4}\int_0^x r_d(S(x'))\,dx',
--   $$
--   which does not depend on $A$; $Z_\Delta=z(1)$ is its final value. The **normalized comparator** (Eq. (51)) is
--   $$
--   K_\Delta(z)=\frac{h_\Delta(s)}{r_d(s)},\qquad s=S(x(z)),
--   $$
--   with $x(z)$ the inverse of $z(x)$. It has eigenvalues $\pm1$ and the same instantaneous projectors as $h_\Delta$; in the variable $z$ the two-level Schrödinger equation reads $i\,dU/dz=AK_\Delta(z)U$.
--
--   **Formalization Note** The inverse $x(z)$ is `invOnUnit` applied to the strictly increasing $z(x)$.
-- source:
--   Schmidhuber and Lloyd, Adiabatic Quantum Phase Estimation, arXiv:2605.22770v1, Eqs. (50)–(51), p. 12

import Mathlib
import Definitions.hex_be.hex_e9.Def_AdiabaticQPE_TwoLevel

namespace AdiabaticQPE

/-!
# Rescaled gap time and the normalized comparator

Schmidhuber and Lloyd, arXiv:2605.22770v1, Eqs. (50)–(51), p. 12. For `d = |Δ|`, the rescaled
gap time is `z(t) = (1/A) ∫₀^t r_d(s(t')) dt'` (50). Writing `t = x T_stage(A)` and
`T_stage(A) = (A/4) Θ_ν(1)`, `z = (Θ_ν(1)/4) ∫₀^x r_d(S(x')) dx'`, which does not depend on `A`.
The normalized comparator is `K_Δ(z) = h_Δ(s(t(z))) / r_d(s(t(z)))` (51), a function of
`z ∈ [0, Z_Δ]`, `Z_Δ` the final value of `z`.
-/

/-- Rescaled gap time as a function of the normalized time `x = t / T_stage(A)`:
`z(x) = (Θ_ν(1)/4) ∫₀^x r_d(S(x')) dx'` (Eq. (50)). -/
noncomputable def gapTime (ν : ℝ) (F : ℝ → ℝ) (d x : ℝ) : ℝ :=
  rcAction ν 1 / 4 * ∫ x' in (0 : ℝ)..x, rGap d (schedX ν F x')

/-- `Z_Δ`, the final value of the rescaled gap time (`x = 1`), with `d = |Δ|`. -/
noncomputable def gapTimeEnd (ν : ℝ) (F : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  gapTime ν F |Δ| 1

/-- **Normalized comparator** `K_Δ(z) = h_Δ(s) / r_d(s)` at `s = S(x(z))`, `x(z)` the inverse of
the gap time `z(x)` (Eq. (51)), `d = |Δ|`. -/
noncomputable def normComparator (ν : ℝ) (F : ℝ → ℝ) (Δ z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s := schedX ν F (invOnUnit (gapTime ν F |Δ|) z)
  (((rGap |Δ| s)⁻¹ : ℝ) : ℂ) • hDelta Δ s

end AdiabaticQPE


