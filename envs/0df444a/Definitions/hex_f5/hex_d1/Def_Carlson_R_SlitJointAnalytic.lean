-- Prove2me | Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
-- name    : Carlson_R_SlitJointAnalytic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:44:16.600122+00:00
-- url     : https://prove2.me/theorems/f5d1d0c6-5875-52d8-8507-09f2240d50bd
-- title:
--   Slit Joint Analytic
-- statement:
--   Definitions and structural lemmas for Slit Joint Analytic, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
end DirichletTransform


