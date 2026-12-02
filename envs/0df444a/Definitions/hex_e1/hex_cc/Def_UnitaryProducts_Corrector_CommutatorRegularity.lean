-- Prove2me | Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
-- name    : UnitaryProducts_Corrector_CommutatorRegularity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:05:09.468354+00:00
-- url     : https://prove2.me/theorems/e1cc76b1-adc9-57e2-9298-d833d80dfd9a
-- title:
--   Commutator Regularity
-- statement:
--   Definitions and structural lemmas for Commutator Regularity, from Michael Jarret (mjarret/products-of-unitaries-lean; see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Rounded Clocks and Finite Precision: Continuous-to-Discrete Quantum Dynamics Transfer Principle development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/CommutatorRegularity.lean

module
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped Matrix.Norms.L2Operator
namespace UnitaryProducts
noncomputable def adLCLM (d : ℕ) : Matrix (Fin d) (Fin d) ℂ →L[ℂ]
    (Matrix (Fin d) (Fin d) ℂ →L[ℂ] Matrix (Fin d) (Fin d) ℂ) :=
  ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)
    - (ContinuousLinearMap.mul ℂ (Matrix (Fin d) (Fin d) ℂ)).flip
end UnitaryProducts


