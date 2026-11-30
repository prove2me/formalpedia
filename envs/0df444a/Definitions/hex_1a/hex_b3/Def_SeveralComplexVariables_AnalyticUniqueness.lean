-- Prove2me | Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
-- name    : SeveralComplexVariables_AnalyticUniqueness
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T05:09:46.836821+00:00
-- url     : https://prove2.me/theorems/1ab3576e-cc6a-4464-bea6-8aed7fb166d3
-- title:
--   Analytic Uniqueness
-- statement:
--   Definitions and structural lemmas for Analytic Uniqueness, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/AnalyticUniqueness.lean

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
@[expose] public section
noncomputable section AnalyticUniqueness
end AnalyticUniqueness


