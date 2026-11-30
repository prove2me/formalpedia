-- Prove2me | Definitions.hex_09.hex_4c.Def_Carlson_R_EulerPoisson
-- name    : Carlson_R_EulerPoisson
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:04:57.198948+00:00
-- url     : https://prove2.me/theorems/094c3cc9-dff1-4d30-85ec-98d6bd4e2553
-- title:
--   Euler Poisson
-- statement:
--   Definitions and structural lemmas for Euler Poisson, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerPoisson.lean

module
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


