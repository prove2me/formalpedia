-- Prove2me | solution 1 for P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:40.421134+00:00
-- url     : https://prove2.me/submissions/59d866e9-eac8-4b0b-93e5-4c2dffe0ceed

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Theorems.hex_f5.hex_0f.Thm_SYK_MatrixAnalysis_eigenvalues_eq_of_basis

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open SYK SYK.MatrixAnalysis
open scoped InnerProductSpace
open Finset
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
namespace SYK.MatrixAnalysis
theorem _root_.solution (T : E →ₗ[𝕜] E) (hT : T.IsPositive) :
    T.isSymmetric_adjoint_comp_self.eigenvalues rfl =
      fun i => (hT.isSymmetric.eigenvalues rfl i) ^ 2 := by
  refine eigenvalues_eq_of_basis _ _ rfl (hT.isSymmetric.eigenvectorBasis rfl) _ ?_ ?_
  · intro i j hij
    have hle := hT.isSymmetric.eigenvalues_antitone rfl hij
    have hj := hT.nonneg_eigenvalues rfl j
    exact pow_le_pow_left₀ hj hle 2
  · intro j
    rw [hT.adjoint_eq, LinearMap.comp_apply, hT.isSymmetric.apply_eigenvectorBasis, map_smul,
      hT.isSymmetric.apply_eigenvectorBasis, smul_smul, ← RCLike.ofReal_mul, sq]
end SYK.MatrixAnalysis
