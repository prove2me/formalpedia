-- Prove2me | Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
-- name    : UnitaryProducts_Walks_Logarithm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:04:40.544503+00:00
-- url     : https://prove2.me/theorems/d8acf159-13a4-5845-a6f2-d5483a51f063
-- title:
--   Logarithm
-- statement:
--   Definitions and structural lemmas for Logarithm, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/Logarithm.lean

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real
namespace UnitaryProducts
open UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def stepProduct (W : ℝ → 𝕄) (N : ℕ) : ℕ → 𝕄
  | 0 => 1
  | n + 1 => W (n / N) * stepProduct W N n
end UnitaryProducts


