-- Prove2me | solution 1 for FiniteEnergyPlane.norm_iteratedFDerivWithin_comp_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-03T20:15:22.921148+00:00
-- url     : https://prove2.me/submissions/e2f3fc36-22cb-4781-9aab-abe8d25d306a

import Mathlib.Analysis.Calculus.ContDiff.Basic



set_option autoImplicit false

namespace FiniteEnergyPlane

open scoped ContDiff Pointwise

theorem norm_iteratedFDerivWithin_comp_add_smul_aux {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : UniqueDiffOn ℝ s) (c : E) (r : ℝ) (hr : r ≠ 0) (m : ℕ) (x : E) (hx : c + r • x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (fun z => f (c + r • z)) {z | c + r • z ∈ s} x‖ =
      |r| ^ m * ‖iteratedFDerivWithin ℝ m f s (c + r • x)‖ := by
  set L : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 r hr) with hL
  have hLx : ∀ y, L y = r • y := fun y => rfl
  set c'' : E := r⁻¹ • c with hc''
  have hfun : (fun z => f (c + r • z)) = fun z => (f ∘ L) (c'' + z) := by
    funext z
    simp only [Function.comp_apply, hLx, hc'', smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul]
  have hset : c'' +ᵥ {z | c + r • z ∈ s} = L ⁻¹' s := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_setOf_eq, vadd_eq_add, Set.mem_preimage, hLx]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [hc'', smul_add, smul_smul, mul_inv_cancel₀ hr] using hz
    · intro hy
      refine ⟨y - c'', ?_, by abel⟩
      simpa [hc'', smul_sub, smul_smul, mul_inv_cancel₀ hr] using hy
  have hpt : L (c'' + x) = c + r • x := by
    rw [hLx, hc'', smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul]
  rw [hfun, iteratedFDerivWithin_comp_add_left, hset,
    L.iteratedFDerivWithin_comp_right f hs (by rw [hpt]; exact hx), hpt]
  set A := iteratedFDerivWithin ℝ m f s (c + r • x)
  have hA : A.compContinuousLinearMap (fun _ => (L : E →L[ℝ] E)) = r ^ m • A := by
    ext v
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, hLx, ContinuousMultilinearMap.smul_apply]
    rw [A.map_smul_univ (fun _ => r) v]
    simp [Finset.prod_const]
  rw [hA, norm_smul, norm_pow, Real.norm_eq_abs]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : UniqueDiffOn ℝ s) (c : E) (r : ℝ) (hr : r ≠ 0) (m : ℕ) (x : E) (hx : c + r • x ∈ s) :
    ‖iteratedFDerivWithin ℝ m (fun z => f (c + r • z)) {z | c + r • z ∈ s} x‖ =
      |r| ^ m * ‖iteratedFDerivWithin ℝ m f s (c + r • x)‖ :=
  norm_iteratedFDerivWithin_comp_add_smul_aux f s hs c r hr m x hx
