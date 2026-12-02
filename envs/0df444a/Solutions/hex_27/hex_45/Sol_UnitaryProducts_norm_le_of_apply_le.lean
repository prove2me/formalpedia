-- Prove2me | solution 1 for UnitaryProducts.norm_le_of_apply_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:11:17.258002+00:00
-- url     : https://prove2.me/submissions/158e0976-b9d9-42b1-b4a3-1af783d921d4

module
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta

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
theorem _root_.solution {M : 𝕄} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖𝒯 M x‖ ≤ C * ‖x‖) :
    ‖M‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]; exact ContinuousLinearMap.opNorm_le_bound _ hC h
end UnitaryProducts
