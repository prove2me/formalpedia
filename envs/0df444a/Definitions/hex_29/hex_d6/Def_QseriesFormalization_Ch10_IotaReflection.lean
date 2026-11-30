-- Prove2me | Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
-- name    : QseriesFormalization_Ch10_IotaReflection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:36:31.543039+00:00
-- url     : https://prove2.me/theorems/29d60a26-8012-5566-ba4c-c16b7c74db62
-- title:
--   Ch10 Iota Reflection
-- statement:
--   Definitions and structural lemmas for Ch10 Iota Reflection, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_IotaReflection.lean

import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def reflectedSectorCert (x : PhiInt) (c : SectorCert x) :
    SectorCert (PhiInt.star x) where
  δ := -c.δ - 1
end Ch10
end QseriesFormalization


