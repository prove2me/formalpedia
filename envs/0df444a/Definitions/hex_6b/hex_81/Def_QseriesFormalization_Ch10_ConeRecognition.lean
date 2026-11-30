-- Prove2me | Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
-- name    : QseriesFormalization_Ch10_ConeRecognition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:37:17.230107+00:00
-- url     : https://prove2.me/theorems/6b816976-40bb-55da-a181-b6c93086cd6f
-- title:
--   Ch10 Cone Recognition
-- statement:
--   Definitions and structural lemmas for Ch10 Cone Recognition, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_ConeRecognition.lean

import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def Tr (x : PhiInt) : Int := 2 * x.a + x.b
def windowComp (x : PhiInt) : Int := x.b - 3 * x.a
def InCones (k r : Int) : Prop := InACone k r ∨ InDCone k r
end Ch10
end QseriesFormalization


