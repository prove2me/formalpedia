-- Prove2me | Definitions.hex_86.hex_92.Def_UnitaryProducts_Spectral_ExactGap
-- name    : UnitaryProducts_Spectral_ExactGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:15:58.162618+00:00
-- url     : https://prove2.me/theorems/8692d0cf-7bc6-53e5-9807-e8704da6e7c0
-- title:
--   Exact Gap
-- statement:
--   Definitions and structural lemmas for Exact Gap, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ExactGap.lean

module
public import Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def finiteSpectralDistance (ev ev' : Fin d → ℝ)
    (S R : Finset (Fin d)) (hS : S.Nonempty) (hR : R.Nonempty) : ℝ :=
  S.inf' hS (fun i ↦ R.inf' hR (fun j ↦ |ev i-ev' j|))
end UnitaryProducts


