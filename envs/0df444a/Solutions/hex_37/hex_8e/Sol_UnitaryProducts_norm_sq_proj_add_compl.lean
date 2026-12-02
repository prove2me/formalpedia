-- Prove2me | solution 1 for UnitaryProducts.norm_sq_proj_add_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:12:41.573904+00:00
-- url     : https://prove2.me/submissions/01a0e438-1446-43f1-8f3c-f1e53fa2a5ab

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_ca.hex_cb.Thm_UnitaryProducts_norm_sq_proj

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical
namespace UnitaryProducts
theorem _root_.solution (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) :
    ‖proj b ev S x‖ ^ 2 + ‖proj b ev Sᶜ x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [norm_sq_proj, norm_sq_proj, ← b.sum_sq_norm_inner_right x, idx, idx]
  simp only [Set.mem_compl_iff]
  exact sum_filter_add_sum_filter_not _ _ _
end UnitaryProducts
