-- Prove2me | solution 1 for UnitaryProducts.conj_argBranch
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:04:54.82246+00:00
-- url     : https://prove2.me/submissions/cfe5318a-d4c8-4210-b4d4-881d98962afc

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
theorem _root_.solution (α : ℝ) (z : ℂ) : (starRingEnd ℂ) (argBranch α z) = argBranch α z := by
  simp [argBranch]
end UnitaryProducts
