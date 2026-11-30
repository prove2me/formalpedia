-- Prove2me | Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
-- name    : QseriesFormalization_Ch10_PrimeOrbit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:19:07.363138+00:00
-- url     : https://prove2.me/theorems/05312e3f-93f1-5355-8423-46c6e8ef4ca4
-- title:
--   Ch10 Prime Orbit
-- statement:
--   Definitions and structural lemmas for Ch10 Prime Orbit, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def normLineMinus (p : Nat) (t : ZMod p) (x : PhiInt) : ZMod p :=
  2 * (x.a : ZMod p) + (1 - t) * (x.b : ZMod p)
def normLinePlus (p : Nat) (t : ZMod p) (x : PhiInt) : ZMod p :=
  2 * (x.a : ZMod p) + (1 + t) * (x.b : ZMod p)
end Ch10
end QseriesFormalization


