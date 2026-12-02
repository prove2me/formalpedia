-- Prove2me | Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
-- name    : UnitaryProducts_Walks_LogarithmDerivative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:17:03.671081+00:00
-- url     : https://prove2.me/theorems/16a8370d-643f-5e94-adae-ec07e821c226
-- title:
--   Logarithm Derivative
-- statement:
--   Definitions and structural lemmas for Logarithm Derivative, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
noncomputable def evolDeriv (X : 𝕄) : 𝕄 →L[ℂ] 𝕄 :=
  (-I) • (mulL (evol X 1) * phiSeries (I • adL X))
end UnitaryProducts


