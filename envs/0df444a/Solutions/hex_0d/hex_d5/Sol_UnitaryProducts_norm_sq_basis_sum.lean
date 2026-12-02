-- Prove2me | solution 1 for UnitaryProducts.norm_sq_basis_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:10:47.926604+00:00
-- url     : https://prove2.me/submissions/7a172dd3-f0f7-4879-923f-aeb405632ce6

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
variable (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
open Classical
namespace UnitaryProducts
theorem _root_.solution (s : Finset (Fin d)) (l : Fin d → ℂ) :
    ‖∑ i ∈ s, l i • b i‖ ^ 2 = ∑ i ∈ s, ‖l i‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, b.orthonormal.inner_sum l l s, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
end UnitaryProducts
