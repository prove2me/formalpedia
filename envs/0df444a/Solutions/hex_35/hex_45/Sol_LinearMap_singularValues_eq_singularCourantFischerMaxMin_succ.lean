-- Prove2me | solution 1 for LinearMap.singularValues_eq_singularCourantFischerMaxMin_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:27:37.949193+00:00
-- url     : https://prove2.me/submissions/8633fa74-5f48-4574-a359-90ee9e3ee1c0

import Definitions.hex_1b.hex_fc.Def_SLT_MatrixInfra_Basic
import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Theorems.hex_5c.hex_cc.Thm_LinearMap_minSingularQuotientOn_le_of_mem
import Theorems.hex_5c.hex_a3.Thm_LinearMap_IsSymmetric_eigenvectorBasis_mem_leadingEigenSubspace
import Theorems.hex_44.hex_c7.Thm_LinearMap_IsSymmetric_finrank_leadingEigenSubspace
import Theorems.hex_2d.hex_0b.Thm_LinearMap_IsSymmetric_exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
import Theorems.hex_c8.hex_1b.Thm_LinearMap_singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace
import Theorems.hex_43.hex_ff.Thm_LinearMap_singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin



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
    (T : E →ₗ[𝕜] F) {n : ℕ} (hn : finrank 𝕜 E = n) (i : Fin n) :
    T.singularValues i = singularCourantFischerMaxMin T (i.1 + 1) := by
  let L : Submodule 𝕜 E :=
    T.isSymmetric_adjoint_comp_self.leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLdim : finrank 𝕜 L = i.1 + 1 := by
    simpa [L] using
      T.isSymmetric_adjoint_comp_self.finrank_leadingEigenSubspace hn (Nat.succ_le_of_lt i.2)
  have hLmem : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ∈ L := by
    let ii : Fin (i.1 + 1) := ⟨i.1, Nat.lt_succ_self i.1⟩
    have hcast : Fin.castLE (Nat.succ_le_of_lt i.2) ii = i := by
      ext
      simp [ii]
    simpa [L, hcast] using
      T.isSymmetric_adjoint_comp_self.eigenvectorBasis_mem_leadingEigenSubspace hn
        (Nat.succ_le_of_lt i.2) ii
  have hb0 : T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i ≠ 0 := by
    simpa using (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn).toBasis.ne_zero i
  haveI : Nonempty { x : L // (x : E) ≠ 0 } :=
    ⟨⟨⟨T.isSymmetric_adjoint_comp_self.eigenvectorBasis hn i, hLmem⟩, hb0⟩⟩
  haveI : Nonempty { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } :=
    ⟨⟨L, hLdim⟩⟩
  have hbd :
      BddAbove (Set.range fun U : { U : Submodule 𝕜 E // finrank 𝕜 U = i.1 + 1 } =>
        minSingularQuotientOn T (U : Submodule 𝕜 E)) := by
    refine ⟨‖T.toContinuousLinearMap‖, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hUpos : 0 < finrank 𝕜 (U : Submodule 𝕜 E) := by
      rw [U.property]
      omega
    haveI : Nontrivial (U : Submodule 𝕜 E) := Module.nontrivial_of_finrank_pos hUpos
    obtain ⟨x, hx0U⟩ := exists_ne (0 : (U : Submodule 𝕜 E))
    have hx0 : (x : E) ≠ 0 := by
      intro hx
      exact hx0U (Subtype.ext hx)
    calc
      minSingularQuotientOn T (U : Submodule 𝕜 E) ≤ singularQuotient T (x : E) :=
        minSingularQuotientOn_le_of_mem T x.property hx0
      _ ≤ ‖T.toContinuousLinearMap‖ := by
        unfold singularQuotient
        exact (div_le_iff₀ (norm_pos_iff.mpr hx0)).mpr
          (T.toContinuousLinearMap.le_opNorm (x : E))
  apply le_antisymm
  · calc
      T.singularValues i ≤ minSingularQuotientOn T L := by
        unfold minSingularQuotientOn
        exact le_ciInf fun x =>
          singularValues_le_singularQuotient_of_mem_gram_leadingEigenSubspace T hn i
            x.val.property x.property
      _ ≤ singularCourantFischerMaxMin T (i.1 + 1) := by
        unfold singularCourantFischerMaxMin
        exact le_ciSup hbd ⟨L, hLdim⟩
  · unfold singularCourantFischerMaxMin
    refine ciSup_le fun U => ?_
    obtain ⟨x, hxU, hxTrailing, hx0⟩ :=
      T.isSymmetric_adjoint_comp_self.exists_ne_zero_mem_inf_trailingEigenSubspace_of_finrank_eq_succ
        hn i U U.property
    exact (minSingularQuotientOn_le_of_mem T hxU hx0).trans
      (singularQuotient_le_singularValues_of_mem_gram_trailingEigenSubspace T hn i hxTrailing hx0)
end LinearMap
