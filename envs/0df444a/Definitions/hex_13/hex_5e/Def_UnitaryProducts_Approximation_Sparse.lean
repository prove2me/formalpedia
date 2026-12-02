-- Prove2me | Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
-- name    : UnitaryProducts_Approximation_Sparse
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:04:07.742167+00:00
-- url     : https://prove2.me/theorems/135e3daa-ec8c-52d5-ac77-8b52d886d42d
-- title:
--   Sparse
-- statement:
--   Definitions and structural lemmas for Sparse, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
def RowSparse (s : ℕ) (A : 𝕄) : Prop := ∀ i, #{j | A i j ≠ 0} ≤ s
noncomputable def maxRowSum (A : 𝕄) : ℝ≥0 := univ.sup fun i ↦ ∑ j, ‖A i j‖₊
noncomputable def maxEntryNorm (A : 𝕄) : ℝ≥0 := univ.sup fun i ↦ univ.sup fun j ↦ ‖A i j‖₊
end UnitaryProducts


