-- Prove2me | solution 1 for UnitaryProducts.inner_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:35.01507+00:00
-- url     : https://prove2.me/submissions/78960162-2094-49fd-8f98-2a186bdceadc

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_91.hex_7a.Thm_UnitaryProducts_inner_basis_sum
public import Theorems.hex_90.hex_a8.Thm_UnitaryProducts_proj_apply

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
theorem _root_.solution (S : Set ℝ) (x : (EuclideanSpace ℂ (Fin d))) (j : Fin d) :
    ⟪b j, proj b ev S x⟫_ℂ = if ev j ∈ S then ⟪b j, x⟫_ℂ else 0 := by
  rw [proj_apply, inner_basis_sum]
  simp [idx]
end UnitaryProducts
