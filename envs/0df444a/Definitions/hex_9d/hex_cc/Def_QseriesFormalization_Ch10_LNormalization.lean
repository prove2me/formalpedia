-- Prove2me | Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
-- name    : QseriesFormalization_Ch10_LNormalization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:52:07.053358+00:00
-- url     : https://prove2.me/theorems/9dccc60f-5807-5162-80c2-2ad03aae8235
-- title:
--   Ch10 LNormalization
-- statement:
--   Definitions and structural lemmas for Ch10 LNormalization, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_LNormalization.lean

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
structure OrientedSectorNormalization {p : Nat} (x : PhiInt)
    (c : GeometricSectorCert x) where
  oriented : PhiInt
  eq_normalized_or_neg :
    oriented = epsZPowMul (-c.lift) x ∨
      oriented = -(epsZPowMul (-c.lift) x)
  window_mod5 : ((windowComp oriented : Int) : ZMod 5) = 1
end Ch10
end QseriesFormalization


