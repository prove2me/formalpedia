-- Prove2me | Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
-- name    : Carlson_R_SlitRecurrence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:46:04.391735+00:00
-- url     : https://prove2.me/theorems/2d084799-f44a-4790-a8fe-d377687b1903
-- title:
--   Slit Recurrence
-- statement:
--   Definitions and structural lemmas for Slit Recurrence, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRecurrence.lean

module
public import Definitions.hex_c8.hex_f1.Def_Carlson_R_ContinuedRecurrence
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Mathlib.Analysis.Analytic.Polynomial
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


