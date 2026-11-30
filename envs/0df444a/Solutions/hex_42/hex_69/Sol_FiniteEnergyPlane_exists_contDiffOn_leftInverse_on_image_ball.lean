-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_leftInverse_on_image_ball
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-27T10:53:38.729047+00:00
-- url     : https://prove2.me/submissions/42c48dc3-ba76-4ff3-a7b1-6d158c286b29

import Mathlib



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

/-- A smooth map between Banach spaces whose derivative at `q₀` is invertible has, on the image of
some small ball around `q₀` (of radius at most a prescribed `ε`), a smooth inverse: the image is
open, the inverse is `C^∞` on it, inverts the map on the ball, and its derivative at `Φ q` is a left
inverse of `DΦ(q)`. -/
theorem exists_contDiffOn_leftInverse_on_image_ball_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E → F) (U : Set E) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (q₀ : E) (hq₀ : q₀ ∈ U)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt Φ (L : E →L[ℝ] F) q₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ Ψ : F → E, IsOpen (Φ '' ball q₀ δ) ∧ ContDiffOn ℝ ∞ Ψ (Φ '' ball q₀ δ) ∧
      ∀ q ∈ ball q₀ δ, Ψ (Φ q) = q ∧
        (fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ E := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hsd : ContDiffAt ℝ ∞ Φ q₀ := hΦ.contDiffAt (hU.mem_nhds hq₀)
  set e := hsd.toOpenPartialHomeomorph Φ hL hn with he_def
  have hecoe : (e : E → F) = Φ := hsd.toOpenPartialHomeomorph_coe hL hn
  have hq₀s : q₀ ∈ e.source := hsd.mem_toOpenPartialHomeomorph_source hL hn
  have hcont : ContinuousOn (fderiv ℝ Φ) U := hΦ.continuousOn_fderiv_of_isOpen hU (by simp)
  set O := U ∩ fderiv ℝ Φ ⁻¹' Set.range ((↑) : (E ≃L[ℝ] F) → E →L[ℝ] F)
  have hO : IsOpen O := hcont.isOpen_inter_preimage hU ContinuousLinearEquiv.isOpen
  have hq₀O : q₀ ∈ O := ⟨hq₀, ⟨L, hL.fderiv.symm⟩⟩
  have hSO : IsOpen (e.source ∩ O) := e.open_source.inter hO
  obtain ⟨δ₁, hδ₁, hδ₁S⟩ := Metric.isOpen_iff.1 hSO q₀ ⟨hq₀s, hq₀O⟩
  refine ⟨min δ₁ ε, lt_min hδ₁ hε, min_le_right _ _, e.symm, ?_, ?_, ?_⟩
  · have hsub : ball q₀ (min δ₁ ε) ⊆ e.source :=
      fun q hq => (hδ₁S (ball_subset_ball (min_le_left _ _) hq)).1
    have := e.isOpen_image_of_subset_source isOpen_ball hsub
    rwa [hecoe] at this
  · rintro y ⟨q, hq, rfl⟩
    have hqS := hδ₁S (ball_subset_ball (min_le_left _ _) hq)
    obtain ⟨hqs, hqU, ⟨f₀', hf₀'⟩⟩ := hqS
    have hinv : e.symm (Φ q) = q := by rw [← hecoe]; exact e.left_inv hqs
    have htar : Φ q ∈ e.target := by rw [← hecoe]; exact e.map_source hqs
    have hcq : ContDiffAt ℝ ∞ Φ q := hΦ.contDiffAt (hU.mem_nhds hqU)
    have hd : HasFDerivAt e (f₀' : E →L[ℝ] F) (e.symm (Φ q)) := by
      rw [hinv, hecoe, hf₀']
      exact (hcq.differentiableAt (by simp)).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm (Φ q)) := by rw [hinv, hecoe]; exact hcq
    exact (e.contDiffAt_symm htar hd hc).contDiffWithinAt
  · intro q hq
    have hqS := hδ₁S (ball_subset_ball (min_le_left _ _) hq)
    obtain ⟨hqs, hqU, ⟨f₀', hf₀'⟩⟩ := hqS
    have hinv : e.symm (Φ q) = q := by rw [← hecoe]; exact e.left_inv hqs
    refine ⟨hinv, ?_⟩
    have htar : Φ q ∈ e.target := by rw [← hecoe]; exact e.map_source hqs
    have hcq : ContDiffAt ℝ ∞ Φ q := hΦ.contDiffAt (hU.mem_nhds hqU)
    have hd : HasFDerivAt e (f₀' : E →L[ℝ] F) (e.symm (Φ q)) := by
      rw [hinv, hecoe, hf₀']
      exact (hcq.differentiableAt (by simp)).hasFDerivAt
    have hc : ContDiffAt ℝ ∞ e (e.symm (Φ q)) := by rw [hinv, hecoe]; exact hcq
    have hsymm : DifferentiableAt ℝ e.symm (Φ q) :=
      (e.contDiffAt_symm htar hd hc).differentiableAt (by simp)
    have hΦd : DifferentiableAt ℝ Φ q := hcq.differentiableAt (by simp)
    have hev : (e.symm ∘ Φ) =ᶠ[𝓝 q] id := by
      filter_upwards [e.open_source.mem_nhds hqs] with q' hq'
      simp only [Function.comp_apply, id]
      rw [← hecoe]; exact e.left_inv hq'
    have h1 := fderiv_comp q (hinv ▸ hsymm : DifferentiableAt ℝ e.symm (Φ q)) hΦd
    rw [hev.fderiv_eq, fderiv_id] at h1
    exact h1.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E → F) (U : Set E) (hU : IsOpen U) (hΦ : ContDiffOn ℝ ∞ Φ U) (q₀ : E) (hq₀ : q₀ ∈ U)
    (L : E ≃L[ℝ] F) (hL : HasFDerivAt Φ (L : E →L[ℝ] F) q₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ ε ∧ ∃ Ψ : F → E, IsOpen (Φ '' ball q₀ δ) ∧ ContDiffOn ℝ ∞ Ψ (Φ '' ball q₀ δ) ∧
      ∀ q ∈ ball q₀ δ, Ψ (Φ q) = q ∧
        (fderiv ℝ Ψ (Φ q)).comp (fderiv ℝ Φ q) = ContinuousLinearMap.id ℝ E :=
  exists_contDiffOn_leftInverse_on_image_ball_aux Φ U hU hΦ q₀ hq₀ L hL ε hε
