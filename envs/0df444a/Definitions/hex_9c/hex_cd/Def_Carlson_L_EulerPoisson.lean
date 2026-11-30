-- Prove2me | Definitions.hex_9c.hex_cd.Def_Carlson_L_EulerPoisson
-- name    : Carlson_L_EulerPoisson
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:25:34.04371+00:00
-- url     : https://prove2.me/theorems/9ccd2708-6797-593c-ba8e-1a2ad617aaa8
-- title:
--   Euler Poisson
-- statement:
--   Definitions and structural lemmas for Euler Poisson, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/EulerPoisson.lean

module
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform


