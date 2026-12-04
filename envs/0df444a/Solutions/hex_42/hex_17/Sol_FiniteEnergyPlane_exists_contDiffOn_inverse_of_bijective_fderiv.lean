-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_inverse_of_bijective_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:22:58.259623+00:00
-- url     : https://prove2.me/submissions/afecea32-dbfe-4763-9f7c-ac8ce45b529d

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.Banach



set_option autoImplicit false

namespace FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem exists_contDiffOn_inverse_of_bijective_fderiv_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (hf : ContDiff ℝ ∞ f) (p₀ : F)
    (hp₀ : Function.Bijective (fderiv ℝ f p₀)) (G : Set F) (hG : G ∈ 𝓝 p₀) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ p₀ ∈ O ∧ O ⊆ G ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- a continuous linear equivalence from a bijective derivative
  have hCLE : ∀ p, Function.Bijective (fderiv ℝ f p) →
      ∃ L : F ≃L[ℝ] E, (L : F →L[ℝ] E) = fderiv ℝ f p := by
    intro p hp
    refine ⟨(LinearEquiv.ofBijective (fderiv ℝ f p : F →ₗ[ℝ] E) hp).toContinuousLinearEquiv, ?_⟩
    ext y
    rfl
  have hdiff : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    ((hf.differentiable (by simp)) p).hasFDerivAt
  obtain ⟨L₀, hL₀⟩ := hCLE p₀ hp₀
  have hf' : HasFDerivAt f (L₀ : F →L[ℝ] E) p₀ := by rw [hL₀]; exact hdiff p₀
  set P := hf.contDiffAt.toOpenPartialHomeomorph f hf' (by simp) with hP
  have hPf : (P : F → E) = f := rfl
  -- points with bijective derivative form an open set
  set B : Set F := {p | Function.Bijective (fderiv ℝ f p)} with hB
  have hBo : IsOpen B := by
    have h1 : B = (fun p => fderiv ℝ f p) ⁻¹'
        Set.range ((↑) : (F ≃L[ℝ] E) → F →L[ℝ] E) := by
      ext p
      simp only [hB, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_range]
      constructor
      · intro hp
        obtain ⟨L, hL⟩ := hCLE p hp
        exact ⟨L, hL⟩
      · rintro ⟨L, hL⟩
        rw [← hL]
        exact L.bijective
    rw [h1]
    exact ContinuousLinearEquiv.isOpen.preimage (hf.continuous_fderiv (by simp))
  set O : Set F := P.source ∩ interior G ∩ B with hO
  have hOo : IsOpen O := (P.open_source.inter isOpen_interior).inter hBo
  have hp₀O : p₀ ∈ O := ⟨⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _,
    mem_interior_iff_mem_nhds.2 hG⟩, hp₀⟩
  set W : Set E := P.target ∩ P.symm ⁻¹' O with hW
  have hWo : IsOpen W := P.continuousOn_symm.isOpen_inter_preimage P.open_target hOo
  refine ⟨O, W, P.symm, hOo, hp₀O, fun p hp => interior_subset hp.1.2, hWo, ?_, ?_, ?_, ?_, ?_,
    fun p hp => hp.2⟩
  · intro p hp
    refine ⟨P.map_source hp.1.1, ?_⟩
    show P.symm (P p) ∈ O
    rw [P.left_inv hp.1.1]
    exact hp
  · intro y hy
    exact hy.2
  · intro p hp
    exact P.left_inv hp.1.1
  · intro y hy
    exact P.right_inv hy.1
  · intro y hy
    obtain ⟨L, hL⟩ := hCLE (P.symm y) hy.2.2
    have hfd : HasFDerivAt P (L : F →L[ℝ] E) (P.symm y) := by
      rw [hL, hPf]; exact hdiff _
    exact (P.contDiffAt_symm hy.1 hfd (by rw [hPf]; exact hf.contDiffAt)).contDiffWithinAt

end FiniteEnergyPlane

open FiniteEnergyPlane

open Topology
open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F → E) (hf : ContDiff ℝ ∞ f) (p₀ : F)
    (hp₀ : Function.Bijective (fderiv ℝ f p₀)) (G : Set F) (hG : G ∈ 𝓝 p₀) :
    ∃ O : Set F, ∃ W : Set E, ∃ g : E → F, IsOpen O ∧ p₀ ∈ O ∧ O ⊆ G ∧ IsOpen W ∧
      Set.MapsTo f O W ∧ Set.MapsTo g W O ∧ (∀ p ∈ O, g (f p) = p) ∧ (∀ y ∈ W, f (g y) = y) ∧
      ContDiffOn ℝ ∞ g W ∧ ∀ p ∈ O, Function.Bijective (fderiv ℝ f p) :=
  exists_contDiffOn_inverse_of_bijective_fderiv_aux f hf p₀ hp₀ G hG
