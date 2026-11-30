-- Prove2me | solution 1 for DirichletTransform.ContDiffNearStdSimplex.faceRestriction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:35:32.441251+00:00
-- url     : https://prove2.me/submissions/0a9d4563-9ddc-4804-b6ec-fc52102f3a53

module
public import Definitions.hex_72.hex_19.Def_StdSimplexMeasure_CoordinateRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_8e.hex_97.Thm_DirichletTransform_stdSimplexCoordMap_mem_face
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
namespace ContDiffNearStdSimplex
theorem _root_.solution {N : ℕ} {f : (ι → ℝ) → ℂ}
    (hf : ContDiffNearStdSimplex N f) (i : ι) :
    ContDiffNearStdSimplex N (stdSimplexFaceRestriction i f) := by
  obtain ⟨U, hU, hsub, hf⟩ := hf
  let V : Set ({j : ι // j ≠ i} → ℝ) := stdSimplexCoordMap i ⁻¹' U
  have hcoord : ContDiff ℝ N (stdSimplexCoordMap (R := ℝ) i) := by
    rw [contDiff_pi]
    intro j
    by_cases hji : j = i
    · subst j
      simp_rw [stdSimplexCoordMap_apply_self]
      fun_prop
    · simp_rw [stdSimplexCoordMap_apply_of_ne i j hji]
      fun_prop
  refine ⟨V, hU.preimage (continuous_stdSimplexCoordMap i), ?_, ?_⟩
  · intro v hv
    exact hsub (stdSimplexCoordMap_mem_face i hv)
  · exact hf.comp hcoord.contDiffOn fun _ hv ↦ hv
end ContDiffNearStdSimplex
end DirichletTransform
