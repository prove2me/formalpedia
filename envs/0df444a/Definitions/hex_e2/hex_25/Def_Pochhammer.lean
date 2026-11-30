-- Prove2me | Definitions.hex_e2.hex_25.Def_Pochhammer
-- name    : Pochhammer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T02:41:42.702294+00:00
-- url     : https://prove2.me/theorems/e225a319-8dd6-5429-ac28-1f55629f7a98
-- title:
--   Pochhammer
-- statement:
--   Definitions and structural lemmas for Pochhammer, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer.lean

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_1c.hex_db.Def_Pochhammer_BetaIntegral
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
set_option autoImplicit true
@[expose] public section


