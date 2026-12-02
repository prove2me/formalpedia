-- Prove2me | solution 1 for UnitaryProducts.norm_comp_compression
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:04.107532+00:00
-- url     : https://prove2.me/submissions/18368e6b-9129-4eab-822c-2449d7acfb08

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Theorems.hex_ce.hex_28.Thm_UnitaryProducts_toEuclideanCLM_specProj
public import Theorems.hex_78.hex_37.Thm_UnitaryProducts_norm_comp_sub_comm
public import Theorems.hex_ba.hex_19.Thm_UnitaryProducts_toEuclideanCLM_one_sub_specProj

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
open Classical
namespace UnitaryProducts
theorem _root_.solution {A A' : 𝕄} (hA : A.IsHermitian) (hA' : A'.IsHermitian)
    (S S' : Set ℝ) :
    ‖(proj hA'.eigenvectorBasis hA'.eigenvalues S'ᶜ).comp
        ((𝒯 A' - 𝒯 A).comp (proj hA.eigenvectorBasis hA.eigenvalues S))‖
      = ‖(1 - specProj hA' S') * (A - A') * specProj hA S‖ := by
  rw [norm_comp_sub_comm, ← Matrix.l2_opNorm_toEuclideanCLM]
  congr 1
  rw [map_mul, map_mul, toEuclideanCLM_one_sub_specProj, toEuclideanCLM_specProj, map_sub,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
end UnitaryProducts
