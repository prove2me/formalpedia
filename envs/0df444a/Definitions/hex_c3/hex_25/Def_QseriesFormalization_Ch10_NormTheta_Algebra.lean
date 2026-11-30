-- Prove2me | Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
-- name    : QseriesFormalization_Ch10_NormTheta_Algebra
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:11:56.243441+00:00
-- url     : https://prove2.me/theorems/c3253070-3d8a-4004-a9a7-ccca65407708
-- title:
--   Ch10 Norm Theta Algebra
-- statement:
--   Definitions and structural lemmas for Ch10 Norm Theta Algebra, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def eps2Mul (x : PhiInt) : PhiInt :=
  ⟨2 * x.a + 3 * x.b, 3 * x.a + 5 * x.b⟩
def eps3Mul (x : PhiInt) : PhiInt :=
  ⟨5 * x.a + 8 * x.b, 8 * x.a + 13 * x.b⟩
def eps4Mul (x : PhiInt) : PhiInt :=
  ⟨13 * x.a + 21 * x.b, 21 * x.a + 34 * x.b⟩
def eps5Mul (x : PhiInt) : PhiInt :=
  ⟨34 * x.a + 55 * x.b, 55 * x.a + 89 * x.b⟩
def PhiInt.phiDvd (c x : PhiInt) : Prop := ∃ y : PhiInt, x = c * y
end Ch10
end QseriesFormalization


