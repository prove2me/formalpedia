-- Prove2me | Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
-- name    : QseriesFormalization_Ch10_SplitPrimeExistence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:10:44.693149+00:00
-- url     : https://prove2.me/theorems/85cb9f65-f98b-5abd-919f-cbe62fb5ea81
-- title:
--   Ch10 Split Prime Existence
-- statement:
--   Definitions and structural lemmas for Ch10 Split Prime Existence, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
structure ShortKernelVector (p : Nat) (t : ZMod p) where
  x : Int
  y : Int
  nonzero : x ≠ 0 ∨ y ≠ 0
  abs_x_le : |x| ≤ (Nat.sqrt p : Int)
  abs_y_le : |y| ≤ (Nat.sqrt p : Int)
  kernel :
    (2 : ZMod p) * (x : ZMod p) +
      (1 - t) * (y : ZMod p) = 0
end Ch10
end QseriesFormalization


