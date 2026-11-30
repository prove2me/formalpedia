-- Prove2me | Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
-- name    : QseriesFormalization_Ch10_UnitClassification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T20:28:46.528157+00:00
-- url     : https://prove2.me/theorems/4b56d67e-83a7-53e3-b381-bac73ff6f19f
-- title:
--   Ch10 Unit Classification
-- statement:
--   Definitions and structural lemmas for Ch10 Unit Classification, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Theorems.hex_fb.hex_76.Thm_QseriesFormalization_Ch10_PhiInt_epsInv_mul_eps
import Theorems.hex_da.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_eps_mul_epsInv

set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def epsUnit : PhiIntˣ where
  val := PhiInt.eps
  inv := PhiInt.epsInv
  val_inv := PhiInt.eps_mul_epsInv
  inv_val := PhiInt.epsInv_mul_eps
end Ch10
end QseriesFormalization


