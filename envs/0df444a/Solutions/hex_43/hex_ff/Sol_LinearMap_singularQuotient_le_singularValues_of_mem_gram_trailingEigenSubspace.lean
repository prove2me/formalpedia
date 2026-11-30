-- Prove2me | solution 1 for LinearMap.singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:47:08.911847+00:00
-- url     : https://prove2.me/submissions/01276819-dba9-4f60-949b-4e304c99e7d0

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_b2.hex_40.Thm_LinearMap_sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self
import Theorems.hex_97.hex_59.Thm_LinearMap_IsSymmetric_rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
import Theorems.hex_cb.hex_ff.Thm_Matrix_singularValues_nonneg
import Theorems.hex_48.hex_df.Thm_Matrix_sq_singularValues_fin


set_option autoImplicit false
open Module
noncomputable section
open LinearMap
variable {𝕜 E F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
namespace LinearMap
theorem _root_.solution
    [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n)
    {x : E} (hx : x ∈ T.isSymmetric_adjoint_comp_self.trailingEigenSubspace hn i)
    (hx0 : x ≠ 0) :
    singularQuotient T x ≤ T.singularValues i := by
  have hsq : singularQuotient T x ^ 2 ≤ T.singularValues i ^ 2 := by
    calc
      singularQuotient T x ^ 2 =
          rayleighQuotient (LinearMap.adjoint T ∘ₗ T) x := by
        rw [sq_singularQuotient_eq_rayleighQuotient_adjoint_comp_self T x]
      _ ≤ T.isSymmetric_adjoint_comp_self.eigenvalues hn i :=
        T.isSymmetric_adjoint_comp_self.rayleighQuotient_le_eigenvalues_of_mem_trailingEigenSubspace
          hn i hx hx0
      _ = T.singularValues i ^ 2 := by
        rw [T.sq_singularValues_fin hn i]
  exact le_of_sq_le_sq hsq (T.singularValues_nonneg i)
end LinearMap
