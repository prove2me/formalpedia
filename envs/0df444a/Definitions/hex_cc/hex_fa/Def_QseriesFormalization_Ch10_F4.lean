-- Prove2me | Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
-- name    : QseriesFormalization_Ch10_F4
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:11:50.97804+00:00
-- url     : https://prove2.me/theorems/ccfa6d74-2156-44d3-9754-693d2b51eb65
-- title:
--   Ch10 F4
-- statement:
--   Definitions and structural lemmas for Ch10 F4, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_F4.lean

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def toF4 (x : PhiInt) : ZMod 2 × ZMod 2 :=
  (↑x.a, ↑x.b)
def discreteLog (x : ZMod 2 × ZMod 2) : ZMod 3 :=
  if x = (1, 0) then 0
  else if x = (1, 1) then 1
  else if x = (0, 1) then 2
  else 0
def f4mul (p q : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1 + p.2 * q.2)
end Ch10
end QseriesFormalization


