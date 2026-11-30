-- Prove2me | Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
-- name    : QseriesFormalization_Ch10_IotaInvariant
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:28:17.535028+00:00
-- url     : https://prove2.me/theorems/798ad86b-c91c-4e0d-b5c3-21eb328f9b69
-- title:
--   Ch10 Iota Invariant
-- statement:
--   Definitions and structural lemmas for Ch10 Iota Invariant, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaInvariant.lean

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def lambdaOf (x : PhiInt) : ZMod 3 := discreteLog (toF4 x)
def iotaCert (x : PhiInt) (c : SectorCert x) : ZMod 3 := c.δ - lambdaOf x
end Ch10
end QseriesFormalization


