-- Prove2me | Definitions.hex_8c.hex_08.Def_Dirichlet_Average
-- name    : Dirichlet_Average
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:05:25.255201+00:00
-- url     : https://prove2.me/theorems/8c08ff5d-d4e9-545f-8732-04070e572119
-- title:
--   Average
-- statement:
--   Definitions and structural lemmas for Average, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average.lean

module
public import Definitions.hex_22.hex_a6.Def_Dirichlet_Average_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_e3.hex_1f.Def_Dirichlet_Average_PowerSeries
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
set_option autoImplicit true
@[expose] public section


