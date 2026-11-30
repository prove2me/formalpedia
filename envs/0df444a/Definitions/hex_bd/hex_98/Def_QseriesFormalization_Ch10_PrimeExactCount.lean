-- Prove2me | Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
-- name    : QseriesFormalization_Ch10_PrimeExactCount
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T00:01:14.958706+00:00
-- url     : https://prove2.me/theorems/bd983646-5f92-50bd-9bba-f449fa545afe
-- title:
--   Ch10 Prime Exact Count
-- statement:
--   Definitions and structural lemmas for Ch10 Prime Exact Count, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeExactCount.lean

import Definitions.hex_e2.hex_10.Def_QseriesFormalization_Ch10_PrimeClassDistinct
import Mathlib.Tactic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
instance instDecidableContributes (x : PhiInt) (c : SectorCert x) :
    Decidable (Contributes x c) := by
  unfold Contributes
  infer_instance
end Ch10
end QseriesFormalization


