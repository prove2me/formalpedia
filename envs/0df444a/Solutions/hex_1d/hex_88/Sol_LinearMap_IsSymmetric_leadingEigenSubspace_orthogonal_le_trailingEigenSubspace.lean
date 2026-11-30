-- Prove2me | solution 1 for LinearMap.IsSymmetric.leadingEigenSubspace_orthogonal_le_trailingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:16.188222+00:00
-- url     : https://prove2.me/submissions/bc7e9f30-8b72-4cb4-80f7-d53ea69c8255

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Definitions.hex_69.hex_85.Def_SLT_MatrixInfra_EYM
import Theorems.hex_6e.hex_64.Thm_LinearMap_IsSymmetric_mem_trailingEigenSubspace_of_repr_eq_zero_lt
import Theorems.hex_5c.hex_a3.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_leadingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
open LinearMap.IsSymmetric
variable {S : E →ₗ[𝕜] E}
namespace LinearMap.IsSymmetric
theorem _root_.solution
    (hS : S.IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    (hS.leadingEigenSubspace hn (Nat.le_of_lt i.2))ᗮ ≤ hS.trailingEigenSubspace hn i := by
  intro x hx
  refine hS.mem_trailingEigenSubspace_of_repr_eq_zero_lt hn i ?_
  intro j hj
  rw [OrthonormalBasis.repr_apply_apply]
  let L : Submodule 𝕜 E := hS.leadingEigenSubspace hn (Nat.le_of_lt i.2)
  have hmem : hS.eigenvectorBasis hn j ∈ L := by
    let jj : Fin i.1 := ⟨j.1, hj⟩
    have hcast : Fin.castLE (Nat.le_of_lt i.2) jj = j := by
      ext
      simp [jj]
    simpa [L, hcast] using
      hS.eigenvectorBasis_mem_leadingEigenSubspace hn (Nat.le_of_lt i.2) jj
  exact (L.mem_orthogonal x).mp hx (hS.eigenvectorBasis hn j) hmem
end LinearMap.IsSymmetric
