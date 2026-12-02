-- Prove2me | Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
-- name    : UnitaryProducts_Spectral_Weyl
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:12:41.460381+00:00
-- url     : https://prove2.me/theorems/4043510d-fece-51bf-b703-e01c6c9feafb
-- title:
--   Weyl
-- statement:
--   Definitions and structural lemmas for Weyl, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/Weyl.lean

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open Finset Matrix Module
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "𝒯" => Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
local notation "𝔼" => EuclideanSpace ℂ (Fin d)
section Rayleigh
variable {ι : Type*} [Fintype ι]
end Rayleigh
noncomputable def sortIdx (d : ℕ) : Fin (Fintype.card (Fin d)) ≃ Fin d :=
  Fintype.equivOfCardEq (Fintype.card_fin _)
end UnitaryProducts


