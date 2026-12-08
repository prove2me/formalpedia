-- Prove2me | Definitions.hex_7d.hex_d2.Def_HighOrderDD_Filter
-- name    : HighOrderDD_Filter
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:11.633797+00:00
-- url     : https://prove2.me/theorems/7dd2e48c-4955-5b45-af60-e62a7710f0c0
-- title:
--   Control Fourier amplitude $Y(\omega,T)$ and quadratic filter function $F_{\alpha\beta}(\omega,T)$ (Eqs. (S36)-(S37))
-- statement:
--   For a switching function $y$ on normalized time,
--   $$Y(\omega,T)=T\int_0^1 y(\tau)e^{i\omega T\tau}\,d\tau\qquad(=\textstyle\int_0^T y(t)e^{i\omega t}dt\ \text{for } T>0,\ \text{Eq. (S36)}),$$
--   and for two switching functions $y_\alpha,y_\beta$ the quadratic filter function is $F_{\alpha\beta}(\omega,T)=Y_\alpha(\omega,T)\,\overline{Y_\beta(\omega,T)}$ (Eq. (S37)).
--
--   **Formalization Note** The normalized (right-hand) form of (S36) is the definition.
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Supplemental Material, Eqs. (S36)-(S37), SM p. 4 (PDF 13)

import Mathlib

set_option autoImplicit false

/-!
Control Fourier amplitudes and quadratic filter functions (L. Kim and M. Marvian, *High-order
dynamical decoupling in the weak-coupling regime*, arXiv:2602.05343v2, Supplemental Material,
Eqs. (S36)-(S37), SM p. 4 (PDF 13)).
-/

noncomputable section

namespace HighOrderDD

/-- The control Fourier amplitude of a switching function `y` on normalized time,
`Y(ω, T) = ∫_0^T y(t) e^{iωt} dt = T ∫_0^1 y(τ) e^{iωTτ} dτ` (arXiv:2602.05343v2, Eq. (S36),
SM p. 4), in its normalized form. -/
def controlAmp (y : ℝ → ℝ) (ω T : ℝ) : ℂ :=
  (T : ℂ) * ∫ τ in (0 : ℝ)..1, (y τ : ℂ) * Complex.exp (Complex.I * ω * T * τ)

/-- The quadratic filter function `F_{αβ}(ω, T) = Y_α(ω, T) Y_β(ω, T)^*`
(arXiv:2602.05343v2, Eq. (S37), SM p. 4). -/
def filterFn (yα yβ : ℝ → ℝ) (ω T : ℝ) : ℂ :=
  controlAmp yα ω T * (starRingEnd ℂ) (controlAmp yβ ω T)

end HighOrderDD


