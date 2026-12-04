-- Prove2me | solution 1 for FiniteEnergyPlane.fderivWithin_I_mul_mem_of_sphere_mem
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T15:45:22.187976+00:00
-- url     : https://prove2.me/submissions/9939b41a-6354-4419-9707-bc8637ac7af8

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology Set
open scoped ContDiff

theorem fderivWithin_I_mul_mem_of_sphere_mem_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F]
    (L : Submodule ℝ F) (hL : IsClosed (L : Set F)) {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F}
    {z : ℂ} (hz : z ∈ U ∩ Metric.sphere (0 : ℂ) 1)
    (hd : DifferentiableWithinAt ℝ u (U ∩ closedBall 0 1) z)
    (hbd : ∀ w ∈ U ∩ Metric.sphere (0 : ℂ) 1, u w ∈ L) :
    fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L := by
  set c : ℝ → ℂ := fun t => z * Complex.exp (t * Complex.I) with hc
  have hc0 : c 0 = z := by simp [hc]
  have hcd : HasDerivAt c (Complex.I * z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have h2 := (h1.cexp).const_mul z
    exact h2.congr_deriv (by simp [mul_comm])
  have hcn : ∀ t, ‖c t‖ = 1 := by
    intro t
    have hz1 : ‖z‖ = 1 := by simpa using hz.2
    simp [hc, Complex.norm_exp_ofReal_mul_I, hz1]
  have hcc : Continuous c := by fun_prop
  set s := c ⁻¹' U with hs
  have hs0 : s ∈ 𝓝 (0 : ℝ) := by
    apply (hU.preimage hcc).mem_nhds
    show c 0 ∈ U
    rw [hc0]; exact hz.1
  have hmaps : MapsTo c s (U ∩ closedBall 0 1) := fun t ht =>
    ⟨ht, by rw [mem_closedBall_zero_iff, hcn t]⟩
  have hcomp : HasDerivAt (u ∘ c) (fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)) 0 := by
    have h := hd.hasFDerivWithinAt
    rw [← hc0] at h
    have := h.comp_hasDerivWithinAt (0 : ℝ) hcd.hasDerivWithinAt hmaps
    rw [hc0] at this
    exact this.hasDerivAt hs0
  rw [hasDerivAt_iff_tendsto_slope] at hcomp
  refine hL.mem_of_tendsto hcomp ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs0] with t ht
  rw [slope_def_module]
  refine L.smul_mem _ (L.sub_mem ?_ ?_)
  · exact hbd _ ⟨ht, by rw [mem_sphere_zero_iff_norm, hcn t]⟩
  · show u (c 0) ∈ L
    rw [hc0]; exact hbd z hz

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Submodule ℝ F) (hL : IsClosed (L : Set F)) {U : Set ℂ} (hU : IsOpen U) {u : ℂ → F}
    {z : ℂ} (hz : z ∈ U ∩ Metric.sphere (0 : ℂ) 1)
    (hd : DifferentiableWithinAt ℝ u (U ∩ closedBall 0 1) z)
    (hbd : ∀ w ∈ U ∩ Metric.sphere (0 : ℂ) 1, u w ∈ L) :
    fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z) ∈ L :=
  fderivWithin_I_mul_mem_of_sphere_mem_aux L hL hU hz hd hbd
