-- Prove2me | Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
-- name    : Young_Hybrid_Separation
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:45:32.60173+00:00
-- url     : https://prove2.me/theorems/26941f9a-d7e4-57e0-9851-55f9b03e2965
-- title:
--   Young hybrid large sieve: Separation definitions
-- statement:
--   Definitions for module `Separation` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.hSep`: $h(\zeta ) = ((1 + R/16) e^{L\zeta } - 1)/R$, $L = min(R, 1)$.
--   - `Young.Hybrid.gSep`: $g(z) = e^{Re z} h(Im z)$; on the sums this is $(m_1 - m_2)/V$.
--   - `Young.Hybrid.expSep`: $E_s(t) = e^{(s-1)t}$ for real $t$.
--   - `Young.Hybrid.psiSep`: $\psi _s(y) = ω_0(y) e^{(s-1) log y}$, which is $ω_0(y) y^{s-1}$ for $y > 0$.
--   - `Young.Hybrid.fSep`: The separated weight $fSep(x + i\zeta ) = v(e^x) \psi _s(e^x h(\zeta ))$.
--   - `Young.Hybrid.vExp`: $x \mapsto  v(e^x)$, as a complex function.
--   - `Young.Hybrid.boxSep`: The box $[log ½, log 8] \times  [0, 5]$ that contains the support of $fSep$.
--   - `Young.Hybrid.ptSep`: The point $x + i\zeta $ attached to $(m_1, m_2)$: $x = log(m_2/M)$ and $\zeta  = (log(m_1/m_2) - log(1 + R/16))/L$, with $R = V/M$ and $L = min(R, 1)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Separation.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid











/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/

/-- `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, `L = min(R, 1)`. -/
noncomputable def hSep (R ζ : ℝ) : ℝ := ((1 + R / 16) * Real.exp (min R 1 * ζ) - 1) / R

/-- `g(z) = e^{Re z} h(Im z)`; on the sums this is `(m₁ - m₂)/V`. -/
noncomputable def gSep (R : ℝ) (z : ℂ) : ℝ := Real.exp z.re * hSep R z.im















/-- `E_s(t) = e^{(s-1)t}` for real `t`. -/
noncomputable def expSep (s : ℂ) (t : ℝ) : ℂ := cexp ((s - 1) * t)









/-- `ψ_s(y) = ω₀(y) e^{(s-1) log y}`, which is `ω₀(y) y^{s-1}` for `y > 0`. -/
noncomputable def psiSep (ω₀ : ℝ → ℝ) (s : ℂ) (y : ℝ) : ℂ := (ω₀ y : ℂ) * expSep s (Real.log y)











/-- The separated weight `fSep(x + iζ) = v(e^x) ψ_s(e^x h(ζ))`. -/
noncomputable def fSep (v ω₀ : ℝ → ℝ) (R : ℝ) (s : ℂ) (z : ℂ) : ℂ :=
  (v (Real.exp z.re) : ℂ) * psiSep ω₀ s (gSep R z)

/-- `x ↦ v(e^x)`, as a complex function. -/
noncomputable def vExp (v : ℝ → ℝ) (x : ℝ) : ℂ := (v (Real.exp x) : ℂ)













/-- The box `[log ½, log 8] × [0, 5]` that contains the support of `fSep`. -/
def boxSep : Set ℂ := {z | z.re ∈ Icc (Real.log (1 / 2)) (Real.log 8) ∧ z.im ∈ Icc (0 : ℝ) 5}















/-- The point `x + iζ` attached to `(m₁, m₂)`: `x = log(m₂/M)` and
`ζ = (log(m₁/m₂) - log(1 + R/16))/L`, with `R = V/M` and `L = min(R, 1)`. -/
noncomputable def ptSep (M V m₁ m₂ : ℝ) : ℂ :=
  ⟨Real.log (m₂ / M), (Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1⟩



end Young.Hybrid


