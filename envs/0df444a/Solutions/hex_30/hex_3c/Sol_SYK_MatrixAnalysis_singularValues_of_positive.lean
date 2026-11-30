-- Prove2me | solution 1 for SYK.MatrixAnalysis.singularValues_of_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:17.989151+00:00
-- url     : https://prove2.me/submissions/deca1ad9-7549-4584-ac85-9bd83f36e62d

module
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Theorems.hex_3f.hex_45.Thm_P2M_SYK_MatrixAnalysis_eigenvalues_adjoint_comp_self_of_positive__4c5a24c4fb2a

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
theorem _root_.solution (T : E →ₗ[𝕜] E) (hT : T.IsPositive)
    (i : Fin (Module.finrank 𝕜 E)) :
    T.singularValues i = hT.isSymmetric.eigenvalues rfl i := by
  rw [T.singularValues_fin rfl, eigenvalues_adjoint_comp_self_of_positive' T hT,
    Real.sqrt_sq (hT.nonneg_eigenvalues rfl i)]
end SYK.MatrixAnalysis
