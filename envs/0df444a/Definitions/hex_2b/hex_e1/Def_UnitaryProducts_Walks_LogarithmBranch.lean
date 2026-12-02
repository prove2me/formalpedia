-- Prove2me | Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
-- name    : UnitaryProducts_Walks_LogarithmBranch
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:04:15.376156+00:00
-- url     : https://prove2.me/theorems/2be108a7-6d74-52c0-8497-da5efc979ac2
-- title:
--   Logarithm Branch
-- statement:
--   Definitions and structural lemmas for Logarithm Branch, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
@[instance_reducible]
noncomputable def matrixCStarAlgebra (d : ℕ) : CStarAlgebra (Matrix (Fin d) (Fin d) ℂ) where
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def argBranch (α : ℝ) (z : ℂ) : ℂ :=
  -((α : ℂ) + ((z * Complex.exp (-(α : ℝ) * I)).arg : ℂ))
def argDomain (α : ℝ) : Set ℂ := {z : ℂ | z * Complex.exp (-(α : ℝ) * I) ∈ Complex.slitPlane}
end UnitaryProducts


