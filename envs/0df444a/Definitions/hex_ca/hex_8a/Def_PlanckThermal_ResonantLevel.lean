-- Prove2me | Definitions.hex_ca.hex_8a.Def_PlanckThermal_ResonantLevel
-- name    : PlanckThermal_ResonantLevel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:50.860424+00:00
-- url     : https://prove2.me/theorems/ca8a3441-3a4f-5f64-95f6-930c9af945eb
-- title:
--   The resonant-level occupation expression $p(t)$ of (G.4)
-- statement:
--   In units $\hbar=1$, for a coupling schedule $g$, inverse temperature $\beta$, dot energy $E$ and initial occupation $p(0)$,
--
--   $$
--   p(t)=p(0)\,e^{-\int_0^tg(r)^2dr}+\frac1{2\pi}\int_{-\infty}^{\infty}d\Omega\,f_\beta(\Omega)\left|\int_0^tds\,g(s)\,e^{-\frac12\int_s^tg(r)^2dr}\,e^{-i(E-\Omega)(t-s)}\right|^2,
--   $$
--
--   with $f_\beta(\Omega)=(1+e^{\beta\Omega})^{-1}$ the Fermi–Dirac distribution.
--
--   This is the occupation of a single fermionic level coupled to a wide-band fermionic bath, Eq. (G.4); Eqs. (G.6) and (G.8) evaluate it for constant and for decaying couplings.
--
--   **Formalization Note** The paper derives (G.4) "following Ref. [33]" in a wide-band thermodynamic limit that it does not spell out; here $p(t)$ is the expression (G.4) by definition. The $\Omega$-integral is a Bochner integral over $\mathbb R$; its integrand is $O(\Omega^{-2})$.
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Supplemental Material G, Eq. (G.4), p. SM 12 (PDF p. 19)

import Mathlib

open MeasureTheory

namespace PlanckThermal

/-!
# The resonant-level occupation expression (G.4)

arXiv:2506.19188v1, Supplemental Material G, Eq. (G.4), p. SM 12.

In units `ℏ = 1`, for a coupling schedule `g : ℝ → ℝ`, inverse temperature `β`, dot energy `E`
and initial occupation `p(0)`:

  `p(t) = p(0) e^{−∫₀ᵗ g(r)² dr} + (1/2π) ∫_{−∞}^{∞} dΩ f_β(Ω) |∫₀ᵗ ds g(s) e^{−½∫ₛᵗ g(r)² dr} e^{−i(E − Ω)(t − s)}|²`,

with `f_β(Ω) = (1 + e^{βΩ})⁻¹` the Fermi–Dirac distribution.

**Formalization Note.** The paper obtains (G.4) for the resonant-level model "following Ref. [33]"
in a wide-band thermodynamic limit it does not spell out; here `p(t)` is the expression (G.4) by
definition. The `Ω`-integral is a Bochner integral over `ℝ`; for locally integrable `g` its
integrand is `O(Ω⁻²)` and integrable.
-/

/-- The Fermi–Dirac distribution `f_β(Ω) = 1/(1 + e^{βΩ})`. -/
noncomputable def fermiDirac (β Ω : ℝ) : ℝ := 1 / (1 + Real.exp (β * Ω))

/-- The occupation `p(t)` of the dot given by the expression (G.4) (units `ℏ = 1`). -/
noncomputable def occupation (g : ℝ → ℝ) (β E p0 t : ℝ) : ℝ :=
  p0 * Real.exp (-∫ r in (0 : ℝ)..t, g r ^ 2) +
    1 / (2 * Real.pi) * ∫ Ω : ℝ, fermiDirac β Ω *
      ‖∫ s in (0 : ℝ)..t, (g s : ℂ) *
          Complex.exp (((-(1 / 2) * ∫ r in s..t, g r ^ 2 : ℝ)) : ℂ) *
          Complex.exp (-Complex.I * ((E - Ω) * (t - s) : ℝ))‖ ^ 2

end PlanckThermal


