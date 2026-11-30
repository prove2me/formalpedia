-- Prove2me | solution 1 for hasDerivAt_of_sq_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:54:19.950074+00:00
-- url     : https://prove2.me/submissions/6a4c35a3-d888-4253-b955-b788918ee94c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {g f : ℂ → ℂ} {z : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 z)
    (hg : ContinuousAt g z) (hsq : ∀ w ∈ U, g w ^ 2 = f w) (hf : DifferentiableAt ℂ f z)
    (hgz : g z ≠ 0) : HasDerivAt g (deriv f z / (2 * g z)) z := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hsum : Tendsto (fun w => g w + g z) (𝓝[≠] z) (𝓝 (2 * g z)) := by
    have : Tendsto (fun w => g w + g z) (𝓝 z) (𝓝 (g z + g z)) := hg.add tendsto_const_nhds
    rw [two_mul]
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : (2 * g z) ≠ 0 := mul_ne_zero two_ne_zero hgz
  have hlim := hf.hasDerivAt.tendsto_slope.div hsum h2
  refine hlim.congr' ?_
  have hev1 : ∀ᶠ w in 𝓝[≠] z, g w + g z ≠ 0 := hsum.eventually_ne h2
  have hev2 : ∀ᶠ w in 𝓝[≠] z, w ∈ U := nhdsWithin_le_nhds hU
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with w hw1 hw2 hw3
  have hzU : z ∈ U := mem_of_mem_nhds hU
  rw [Pi.div_apply, slope_def_field, slope_def_field, ← hsq w hw2, ← hsq z hzU]
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hw3
  field_simp
  ring
