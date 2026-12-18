-- Prove2me | solution 1 for IdentifyControl.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:47.346048+00:00
-- url     : https://prove2.me/submissions/5a300691-7e27-4590-b51d-d33c44a5439d

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling

set_option autoImplicit false

open IdentifyControl

theorem solution {E : Type} [Fintype E] (X : Set (E → ℝ)) (hne : X.Nonempty) (hX : Convex ℝ X)
    (C : Set ((E → ℝ) → ℝ)) (hC : ∃ c ∈ C, ¬ ConvexOn ℝ X c) :
    ∀ S : Finset E, ¬ IsControlling X C S := by
  intro S hS
  obtain ⟨c, hc, hnc⟩ := hC
  apply hnc
  refine ⟨hX, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ X := hX hx hy ha hb hab
  obtain ⟨γ, hγ⟩ := hS c hc _ hz
  have h1 := hγ x hx
  have h2 := hγ y hy
  have hlin : ∑ e ∈ S, γ e * (a • x + b • y) e =
      a * ∑ e ∈ S, γ e * x e + b * ∑ e ∈ S, γ e * y e := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun e _ => by ring)
  rw [hlin] at h1 h2
  simp only [smul_eq_mul]
  set P := ∑ e ∈ S, γ e * x e
  set Q := ∑ e ∈ S, γ e * y e
  set cz := c (a • x + b • y)
  have key := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have e : a * (cz + (a * P + b * Q)) + b * (cz + (a * P + b * Q)) = cz + (a * P + b * Q) := by
    rw [← add_mul, hab, one_mul]
  rw [e] at key
  nlinarith
