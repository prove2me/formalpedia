-- Prove2me | Definitions.hex_9c.hex_18.Def_SeveralComplexVariables_CauchyDerivatives
-- name    : SeveralComplexVariables_CauchyDerivatives
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:56:33.615769+00:00
-- url     : https://prove2.me/theorems/9c1894e2-2e15-4e3d-ba49-8a4a7d4ecafb
-- title:
--   Cauchy Derivatives
-- statement:
--   Definitions and structural lemmas for Cauchy Derivatives, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/CauchyDerivatives.lean

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Complex.CauchyIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Metric Filter Set
open scoped Topology
@[expose] public section
noncomputable section
end


