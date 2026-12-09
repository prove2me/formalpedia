-- Prove2me | Definitions.hex_94.hex_32.Def_Helfgott_Flines
-- name    : Helfgott_Flines
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-09T10:57:37.402369+00:00
-- url     : https://prove2.me/theorems/9432605a-8175-5588-a2d5-a016fb6d0e47
-- title:
--   Plancherel data and the Mellin transform $F(t)$ with its derivative
-- statement:
--   For a smoothing $\varphi:\mathbb R\to\mathbb C$ with $\Phi(u)=e^{-u/2}\varphi(e^{-u})$ continuous and decaying like $Ce^{-c|u|}$ (recorded in the structure $\mathrm{PlancherelData}(\varphi,C,c)$), define $F(t)=\mathcal F\Phi(t/2\pi)$, the Mellin transform of $\varphi$ on the line $\Re s=1/2$. Define also the derivative kernel $\Phi_D(x)=(-2\pi i x)\Phi(x)$ and $F'(t)=(2\pi)^{-1}\mathcal F\Phi_D(t/2\pi)$.

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG

open Complex MeasureTheory Set Filter FourierTransform
open scoped Real

namespace Helfgott

/-- Mellin–Plancherel hypotheses for a smoothing `φ`: `Φ(u) = e^{−u/2} φ(e^{−u})` is continuous
and decays like `C e^{−c|u|}`. -/
structure PlancherelData (φ : ℝ → ℂ) (C c : ℝ) : Prop where
  cont : Continuous (PhiG φ)
  c_pos : 0 < c
  bound : ∀ u : ℝ, ‖PhiG φ u‖ ≤ C * Real.exp (-(c * |u|))

/-- The integrand of the derivative `flineDG φ`. -/
noncomputable def PhiDG (φ : ℝ → ℂ) (x : ℝ) : ℂ := (-2 * π * I * x) • PhiG φ x

/-- `flineG φ t = 𝓕 (PhiG φ) (t / 2π)`, the Mellin transform of `φ` on `ℜ s = 1/2`. -/
noncomputable def flineG (φ : ℝ → ℂ) (t : ℝ) : ℂ := 𝓕 (PhiG φ) (t / (2 * π))

/-- The derivative of `flineG φ`. -/
noncomputable def flineDG (φ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (1 / (2 * π) : ℝ) • 𝓕 (PhiDG φ) (t / (2 * π))

end Helfgott


