-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_weighted_amplified_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:28:58.885161+00:00
-- url     : https://prove2.me/submissions/050ff688-926a-4311-aa74-7ad862d5534d

import Mathlib
import Theorems.hex_28.hex_50.Thm_DirectedGlobalMincut_Sampling_global_weighted_sampling_bound
import Theorems.hex_d6.hex_74.Thm_DirectedGlobalMincut_Sampling_repetition_exact

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ) (hw : ∀ e, 0 ≤ w e)
    (L : ℝ) (hL : 0 < L) (hcut : ∀ S, IsCut S → L ≤ ∑ e ∈ G.enteringArcs S, w e) (t R : ℕ) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∀ S, IsCut S →
        (r ∉ S → ∑ x : Fin R → Finset (Fin m), (∏ i, (μ₁ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects G (x i) S then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R) ∧
        (r ∈ S → ∑ x : Fin R → Finset (Fin m), (∏ i, (μ₂ (x i)).toReal) *
            (if ∀ i, ¬ OneRespects (reverseGraph G) (x i) (Finset.univ \ S) then 1 else 0) ≤
          ((∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1) ^ R) := by
  obtain ⟨μ₁, μ₂, h1, h2, hb⟩ := global_weighted_sampling_bound G r w hw L hL hcut t
  refine ⟨μ₁, μ₂, h1, h2, fun S hS => ⟨fun hr => ?_, fun hr => ?_⟩⟩
  · have h := (repetition_exact μ₁ (fun T => OneRespects G T S) R).2 _ ((hb S hS).1 hr)
    have e : 1 - (2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1)) =
        (∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1 := by ring
    rw [e] at h
    convert h using 1
  · have h := (repetition_exact μ₂ (fun T => OneRespects (reverseGraph G) T (Finset.univ \ S)) R).2 _
      ((hb S hS).2 hr)
    have e : 1 - (2 - (∑ e ∈ G.enteringArcs S, w e) / L - (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1)) =
        (∑ e ∈ G.enteringArcs S, w e) / L + (2 : ℝ)⁻¹ ^ t * ((n : ℝ) - 1) - 1 := by ring
    rw [e] at h
    convert h using 1
