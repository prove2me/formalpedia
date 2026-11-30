-- Prove2me | Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
-- name    : Carlson_R_SlitIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:50:11.100131+00:00
-- url     : https://prove2.me/theorems/2c52880e-04ff-53b7-b543-7a04dc8015a4
-- title:
--   Slit Integral
-- statement:
--   Definitions and structural lemmas for Slit Integral, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
end DirichletTransform
end


