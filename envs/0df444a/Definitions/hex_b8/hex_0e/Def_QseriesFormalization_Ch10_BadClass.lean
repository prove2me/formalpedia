-- Prove2me | Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
-- name    : QseriesFormalization_Ch10_BadClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:44:46.777213+00:00
-- url     : https://prove2.me/theorems/b80e4a0b-af1e-5ed0-a4fb-f6bf91a8914c
-- title:
--   Ch10 Bad Class
-- statement:
--   Definitions and structural lemmas for Ch10 Bad Class, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_BadClass.lean

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def BadIota (x : PhiInt) (c : SectorCert x) : Prop := iotaCert x c = 2
def Contributes (x : PhiInt) (c : SectorCert x) : Prop := iotaCert x c ≠ 2
def ConjugateBadPair (x : PhiInt) (c : SectorCert x) : Prop :=
  BadIota x c ∧ BadIota (PhiInt.star x) (reflectedSectorCert x c)
end Ch10
end QseriesFormalization


