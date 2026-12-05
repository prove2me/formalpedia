-- Prove2me | solution 1 for FlowCalculus.exists_smooth_flow_of_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T10:04:31.114622+00:00
-- url     : https://prove2.me/submissions/223ec1cc-4b42-452c-90d9-b31043d2b5a8

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Theorems.hex_ee.hex_4d.Thm_FlowCalculus_exists_continuous_bijective_complete_flow
import Theorems.hex_26.hex_a9.Thm_FlowCalculus_contDiff_complete_solution_family
import Theorems.hex_2d.hex_21.Thm_FlowCalculus_smooth_flow_spatial_derivative_injective
import Theorems.hex_71.hex_0f.Thm_FlowCalculus_exists_unique_global_trajectory_of_compact_support
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Comp

open scoped ContDiff
set_option autoImplicit false

set_option autoImplicit false

theorem FlowCalculus.exists_smooth_flow_of_compact_support_aux
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (hX : ContDiff ℝ ∞ X)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ y, y ∉ K → X y = 0) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  set X' : ℝ → E → E := fun _ y => X y with hX'_def
  have hX' : ContDiff ℝ ∞ (fun p : ℝ × E => X' p.1 p.2) := hX.comp contDiff_snd
  obtain ⟨K, hK, hKX⟩ := hsupp
  have hsupp' : ∃ K : Set E, IsCompact K ∧ ∀ t y, y ∉ K → X' t y = 0 :=
    ⟨K, hK, fun _ y hy => hKX y hy⟩
  obtain ⟨ψ, hc, -, h0, -, hd⟩ := FlowCalculus.exists_continuous_bijective_complete_flow X' hX' hsupp'
  have hψ : ContDiff ℝ ∞ (fun p : ℝ × E => ψ p.1 p.2) :=
    FlowCalculus.contDiff_complete_solution_family X' ψ hX' hc h0 hd
  have hflow : ∀ t x, HasDerivAt (fun s => ψ s x) (X (ψ t x)) t := hd
  have hgrp : ∀ s t x, ψ s (ψ t x) = ψ (s + t) x := by
    intro s t x
    obtain ⟨γ, -, huniq⟩ :=
      FlowCalculus.exists_unique_global_trajectory_of_compact_support X' hX' hsupp' 0 (ψ t x)
    have h1 : (fun s => ψ s (ψ t x)) = γ :=
      huniq _ ⟨h0 _, fun s => hflow s (ψ t x)⟩
    have h2 : (fun s => ψ (s + t) x) = γ :=
      huniq _ ⟨by simp, fun s => HasDerivAt.comp_add_const s t (hflow (s + t) x)⟩
    exact congrFun (h1.trans h2.symm) s
  have hdiff : ∀ t, Differentiable ℝ (ψ t) := fun t =>
    ((hψ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) : _)
  refine ⟨ψ, hψ, h0, hgrp, hflow,
    FlowCalculus.smooth_flow_spatial_derivative_injective X' ψ hX' hψ h0 hd, ?_⟩
  intro t x
  have hA : HasDerivAt (fun s => ψ t (ψ s x)) (fderiv ℝ (ψ t) x (X x)) 0 := by
    have := HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (l := ψ t)
      (by rw [h0]; exact (hdiff t x).hasFDerivAt) (hflow 0 x)
    rw [h0] at this
    exact this
  have hB : HasDerivAt (fun s => ψ t (ψ s x)) (X (ψ t x)) 0 := by
    have := HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact hflow t x)
    simp only [hgrp]
    exact this
  exact hA.unique hB

open FlowCalculus

theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : E → E) (hX : ContDiff ℝ ∞ X)
    (hsupp : ∃ K : Set E, IsCompact K ∧ ∀ y, y ∉ K → X y = 0) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      (∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t) ∧
      (∀ t x, Function.Injective (fderiv ℝ (Φ t) x)) ∧
      (∀ t x, fderiv ℝ (Φ t) x (X x) = X (Φ t x)) :=
  FlowCalculus.exists_smooth_flow_of_compact_support_aux X hX hsupp
