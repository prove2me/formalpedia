-- Prove2me | Definitions.hex_63.hex_64.Def_UnitaryProducts_Spectral_ProjectionGeometry
-- name    : UnitaryProducts_Spectral_ProjectionGeometry
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:13:20.758172+00:00
-- url     : https://prove2.me/theorems/63644269-8687-575a-bbc4-19772959de6e
-- title:
--   Projection Geometry
-- statement:
--   Definitions and structural lemmas for Projection Geometry, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/ProjectionGeometry.lean

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped InnerProductSpace Matrix.Norms.L2Operator
namespace UnitaryProducts
namespace ProjectionGeometry
variable {𝕜 E : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
end ProjectionGeometry
end UnitaryProducts


