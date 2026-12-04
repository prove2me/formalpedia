-- Prove2me | solution 1 for RoughSurfaceScattering.upper_ansatz_grad_boundary_limit
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T02:03:34.441382+00:00
-- url     : https://prove2.me/submissions/7b90b1a0-456a-477d-86e5-49436135b116
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_ee.hex_f1.Thm_RoughSurfaceScattering_upper_layer_grad_trace
import Theorems.hex_65.hex_d3.Thm_RoughSurfaceScattering_upper_layer_grad_interior_bound

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∃ g : ℝ → (R2 →L[ℝ] ℂ),
      (∀ s : ℝ, Tendsto (fun x => if f (x 0) < x 1 then
          fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x else g (x 0))
        (𝓝[stripPlus f h] (gpt f s)) (𝓝 (g s))) ∧
      ∃ C : ℝ, ∀ x ∈ stripPlus f h, ‖(if f (x 0) < x 1 then
          fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) x
            else g (x 0))‖ ≤ C := by
  obtain ⟨g, hgc, hlim⟩ := upper_layer_grad_trace f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ
  obtain ⟨C, hC⟩ := upper_layer_grad_interior_bound f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ h hh
  have hfc : Continuous f := hf.1.continuous
  have hcl : closure (Dplus f) ⊆ {x : R2 | f (x 0) ≤ x 1} :=
    closure_minimal (fun x (hx : f (x 0) < x 1) => (le_of_lt hx : f (x 0) ≤ x 1))
      (isClosed_le (by fun_prop) (by fun_prop))
  have hgx : ∀ x : R2, x 1 = f (x 0) → x = gpt f (x 0) := fun x hx1 => by
    ext i; fin_cases i <;> simp [gpt, pt, hx1]
  refine ⟨g, fun s => ?_, ⟨C, fun x hx => ?_⟩⟩
  · have hsub : stripPlus f h ⊆ Dplus f ∪ {x : R2 | x 1 = f (x 0)} := by
      intro x hx
      by_cases hxD : f (x 0) < x 1
      · exact Or.inl hxD
      · exact Or.inr (le_antisymm (not_lt.1 hxD) (hcl hx.1))
    refine tendsto_nhdsWithin_mono_left hsub ?_
    rw [nhdsWithin_union]
    refine Tendsto.sup ?_ ?_
    · refine (hlim s).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : f (x 0) < x 1)
      simp [hx]
    · have h0 : Tendsto (fun x : R2 => x 0) (𝓝[{x : R2 | x 1 = f (x 0)}] (gpt f s)) (𝓝 s) := by
        have := ((by fun_prop : Continuous fun x : R2 => x 0).tendsto (gpt f s)).mono_left
          (nhdsWithin_le_nhds (s := {x : R2 | x 1 = f (x 0)}))
        simpa [gpt, pt] using this
      have := (hgc.tendsto s).comp h0
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : x 1 = f (x 0))
      have hn : ¬ f (x 0) < x 1 := by rw [hx]; exact lt_irrefl _
      simp [hn]
  · have hxh : x 1 ≤ h := not_lt.1 hx.2
    by_cases hxD : f (x 0) < x 1
    · simp only [hxD, if_true]
      exact hC x hxD hxh
    · have hx1 : x 1 = f (x 0) := le_antisymm (not_lt.1 hxD) (hcl hx.1)
      simp only [hxD, if_false]
      have hq := hgx x hx1
      have hxc : gpt f (x 0) ∈ closure (Dplus f) := hq ▸ hx.1
      have : (𝓝[Dplus f] (gpt f (x 0))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
      have hl := hlim (x 0)
      have hfl : f (x 0) ≤ fsup f := by
        obtain ⟨-, -, ⟨C', hC'⟩, -, -⟩ := hf
        exact le_ciSup ⟨C', by rintro _ ⟨t, rfl⟩; have := hC' t; rw [abs_le] at this; linarith⟩ _
      have hlt : (gpt f (x 0)) 1 < h := by simp [gpt, pt]; linarith
      have hev : ∀ᶠ y in 𝓝[Dplus f] (gpt f (x 0)),
          ‖fderiv ℝ (fun y => doubleLayer f kp hm 1 φ y + singleLayer f kp hm 1 ψ y) y‖ ≤ C := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          (((by fun_prop : Continuous fun y : R2 => y 1).continuousAt).eventually
            (gt_mem_nhds hlt))] with y hy hy2
        exact hC y hy hy2.le
      exact le_of_tendsto hl.norm hev
