-- Prove2me | solution 1 for UnitaryProducts.adjoint_proj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:13:22.554976+00:00
-- url     : https://prove2.me/submissions/82fd0b9c-4bd3-4136-9d88-cf184d147c53

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_51.hex_4d.Thm_UnitaryProducts_inner_proj_left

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
theorem _root_.solution (S : Set ℝ) :
    ContinuousLinearMap.adjoint (proj b ev S) = proj b ev S :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ inner_proj_left b ev S x y).symm
end UnitaryProducts
