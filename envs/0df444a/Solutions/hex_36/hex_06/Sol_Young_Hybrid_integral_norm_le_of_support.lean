-- Prove2me | solution 1 for Young.Hybrid.integral_norm_le_of_support
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:49:07.849393+00:00
-- url     : https://prove2.me/submissions/18eae0c9-b93d-40d0-9b6d-1c74d9516f9e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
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













































































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- If `‖g‖ ≤ B` on a set `S` of finite measure and `g = 0` off `S`, then `∫ ‖g‖ ≤ vol(S) B`. -/
theorem solution {E : Type*} [NormedAddCommGroup E] {g : ℂ → E} {S : Set ℂ}
    (hS : MeasurableSet S) (hSf : volume S < ⊤) {B : ℝ}
    (hgB : ∀ v, ‖g v‖ ≤ B) (hg0 : ∀ v, v ∉ S → g v = 0) :
    ∫ v, ‖g v‖ ≤ volume.real S * B := by
  have : (fun v ↦ ‖g v‖) = S.indicator (fun v ↦ ‖g v‖) := by
    ext v
    by_cases hv : v ∈ S
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv, hg0 v hv, norm_zero]
  rw [this, integral_indicator hS]
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSf.ne
  calc ∫ v in S, ‖g v‖ ≤ ∫ _v in S, B :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const B) (Filter.Eventually.of_forall hgB)
    _ = volume.real S * B := by rw [setIntegral_const, smul_eq_mul]
