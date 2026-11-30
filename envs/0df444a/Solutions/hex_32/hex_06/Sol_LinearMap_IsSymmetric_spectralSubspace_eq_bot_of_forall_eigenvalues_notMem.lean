-- Prove2me | solution 1 for LinearMap.IsSymmetric.spectralSubspace_eq_bot_of_forall_eigenvalues_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:45.880003+00:00
-- url     : https://prove2.me/submissions/849f1e7f-06da-42fd-9751-5f204c401c4f

import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Definitions.hex_a9.hex_98.Def_SLT_MatrixInfra_Perturb
import Theorems.hex_e7.hex_dc.Thm_LinearMap_IsSymmetric_eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
    (hA : A.IsSymmetric) (hn : finrank 𝕜 E = n) {I : Set ℝ}
    (hnot : ∀ i : Fin n, hA.eigenvalues hn i ∉ I) :
    hA.spectralSubspace hn I = ⊥ := by
  ext x
  constructor
  · intro hx
    have hrepr : (hA.eigenvectorBasis hn).repr x = 0 := by
      ext i
      exact hA.eigenvectorBasis_repr_eq_zero_of_mem_spectralSubspace hn (hnot i) hx
    have hx0 : x = 0 := (hA.eigenvectorBasis hn).repr.injective (by simpa using hrepr)
    rw [hx0]
    exact Submodule.zero_mem ⊥
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _
end LinearMap.IsSymmetric
