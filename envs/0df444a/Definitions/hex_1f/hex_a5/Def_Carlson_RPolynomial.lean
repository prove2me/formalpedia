-- Prove2me | Definitions.hex_1f.hex_a5.Def_Carlson_RPolynomial
-- name    : Carlson_RPolynomial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T17:37:50.412133+00:00
-- url     : https://prove2.me/theorems/1fa56080-3497-541e-bdbf-740f147b9621
-- title:
--   RPolynomial
-- statement:
--   Definitions and structural lemmas for RPolynomial, from Bastiaan J. Braams (bjbraams/lean-codes; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Carlson special functions via complex Dirichlet averages development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/RPolynomial.lean

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_e4.hex_a2.Def_Carlson_RPolynomial_SharpEstimates
public import Definitions.hex_cd.hex_63.Def_Carlson_RPolynomial_Binomial
public import Definitions.hex_23.hex_d7.Def_Carlson_RPolynomial_Transform
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
set_option autoImplicit true
@[expose] public section


