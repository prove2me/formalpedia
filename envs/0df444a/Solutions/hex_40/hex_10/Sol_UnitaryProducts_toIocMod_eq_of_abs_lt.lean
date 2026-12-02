-- Prove2me | solution 1 for UnitaryProducts.toIocMod_eq_of_abs_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:53.298798+00:00
-- url     : https://prove2.me/submissions/a0175dc4-a42f-4a1c-b518-fe5839d90d6d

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
theorem _root_.solution {ψ : ℝ} (h : |ψ| < π) :
    toIocMod Real.two_pi_pos (-π) ψ = ψ :=
  (toIocMod_eq_self _).2 ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩
end UnitaryProducts
