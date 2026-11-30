-- Prove2me | solution 1 for exists_inverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:18.18465+00:00
-- url     : https://prove2.me/submissions/6b463a3d-8c11-41c6-a99b-39dba61db20e

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_bc.hex_db.Thm_isOpen_image_of_injOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) (hUc : IsPreconnected Ω) {f : ℂ → ℂ}
    (hfd : DifferentiableOn ℂ f Ω) (hfinj : InjOn f Ω) (hmaps : MapsTo f Ω (ball 0 1))
    (hsurj : SurjOn f Ω (ball 0 1)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      G '' ball 0 1 = Ω := by
  classical
  set G := Function.invFunOn f Ω with hG
  have hGmem : ∀ w ∈ ball (0 : ℂ) 1, G w ∈ Ω ∧ f (G w) = w := fun w hw =>
    Function.invFunOn_pos (hsurj hw)
  have hGf : ∀ z ∈ Ω, G (f z) = z := fun z hz =>
    hfinj (hGmem _ (hmaps hz)).1 hz (hGmem _ (hmaps hz)).2
  refine ⟨G, ?_, ?_, ?_⟩
  · intro w hw
    have hwn : ball (0 : ℂ) 1 ∈ 𝓝 w := isOpen_ball.mem_nhds hw
    obtain ⟨hGw, hfGw⟩ := hGmem w hw
    have hcont : ContinuousAt G w := by
      rw [ContinuousAt, (nhds_basis_opens (G w)).tendsto_right_iff]
      rintro V ⟨hV, hVo⟩
      have hopen : IsOpen (f '' (V ∩ Ω)) :=
        isOpen_image_of_injOn hΩ hUc hfd hfinj inter_subset_right (hVo.inter hΩ)
      have hmem : w ∈ f '' (V ∩ Ω) := ⟨G w, ⟨hV, hGw⟩, hfGw⟩
      filter_upwards [hopen.mem_nhds hmem] with y hy
      obtain ⟨z, ⟨hzV, hzΩ⟩, rfl⟩ := hy
      rw [hGf z hzΩ]; exact hzV
    have hfder : HasDerivAt f (deriv f (G w)) (G w) :=
      (hfd.differentiableAt (hΩ.mem_nhds hGw)).hasDerivAt
    have hne := deriv_ne_zero_of_injOn hΩ hfd hfinj hGw
    have hev : ∀ᶠ y in 𝓝 w, f (G y) = y := by
      filter_upwards [hwn] with y hy using (hGmem y hy).2
    exact (hfder.of_local_left_inverse hcont hne hev).differentiableAt.differentiableWithinAt
  · intro w hw w' hw' h
    rw [← (hGmem w hw).2, ← (hGmem w' hw').2, h]
  · ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (hGmem w hw).1
    · intro hz; exact ⟨f z, hmaps hz, hGf z hz⟩
