-- Prove2me | solution 1 for LinearMap.IsSymmetric.spectralSubspace_eq_orthogonal_span_eigenvectorBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:08.338245+00:00
-- url     : https://prove2.me/submissions/3fa8bfe1-6bdd-4a67-adad-3b2059ba95c6

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_e7.hex_dc.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
import Theorems.hex_eb.hex_cf.Thm_LinearMap_IsSymmetric_mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero

set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
variable [FiniteDimensional 𝕜 E]
variable [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {A B : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution {n : ℕ}
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ} {k : Fin n}
    (hk_not : hA.eigenvalues hn k ∉ I)
    (hmem : ∀ j : Fin n, j ≠ k → hA.eigenvalues hn j ∈ I) :
    hA.spectralSubspace hn I = (𝕜 ∙ hA.eigenvectorBasis hn k)ᗮ := by
  ext x
  constructor
  · intro hx
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [← OrthonormalBasis.repr_apply_apply]
    exact hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn hk_not hx
  · intro hx
    refine hA.mem_spectralSubspace_of_eigenvectorBasis_repr_eq_zero hn ?_
    intro j hj
    have hjk : j = k := by
      by_contra hne
      exact hj (hmem j hne)
    subst j
    rw [OrthonormalBasis.repr_apply_apply]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx)
end LinearMap.IsSymmetric
