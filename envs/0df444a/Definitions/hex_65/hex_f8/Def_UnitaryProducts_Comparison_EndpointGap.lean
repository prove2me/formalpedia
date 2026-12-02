-- Prove2me | Definitions.hex_65.hex_f8.Def_UnitaryProducts_Comparison_EndpointGap
-- name    : UnitaryProducts_Comparison_EndpointGap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:14:57.095058+00:00
-- url     : https://prove2.me/theorems/65f8c538-7b00-5e70-8a9e-a5c2b5cece6f
-- title:
--   Endpoint Gap
-- statement:
--   Definitions and structural lemmas for Endpoint Gap, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Comparison/EndpointGap.lean

module
public import Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def endpointComplement {D : 𝕄} (hD : D.IsHermitian) (m r γ : ℝ) : Finset (Fin d) :=
  @Finset.filter _ (fun i ↦ r + γ/2 < |hD.eigenvalues i-m|) (Classical.decPred _) univ
noncomputable def endpointSeparation {D : 𝕄} (hD : D.IsHermitian) (m r γ : ℝ)
    (hne : (endpointComplement hD m r γ).Nonempty) : ℝ :=
  (endpointComplement hD m r γ).inf' hne (fun i ↦ |hD.eigenvalues i-m|-r)
end UnitaryProducts


