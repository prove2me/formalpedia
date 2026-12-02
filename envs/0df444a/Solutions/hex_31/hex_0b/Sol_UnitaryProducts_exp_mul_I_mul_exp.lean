-- Prove2me | solution 1 for UnitaryProducts.exp_mul_I_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:53.914979+00:00
-- url     : https://prove2.me/submissions/16f34ed2-aa8c-4d7c-9719-85c8b93ea924

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {α θ : ℝ} :
    Complex.exp ((θ : ℂ) * I) * Complex.exp (-(α : ℝ) * I)
      = Complex.exp (((θ - α : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring
end UnitaryProducts
