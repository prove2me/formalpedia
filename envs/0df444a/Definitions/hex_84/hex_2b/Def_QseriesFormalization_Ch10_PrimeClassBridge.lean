-- Prove2me | Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
-- name    : QseriesFormalization_Ch10_PrimeClassBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:47:46.749128+00:00
-- url     : https://prove2.me/theorems/842b9680-04e5-55ef-8db9-bee7b5d68c31
-- title:
--   Ch10 Prime Class Bridge
-- statement:
--   Definitions and structural lemmas for Ch10 Prime Class Bridge, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
structure PrimeClassAtom (base : PhiInt) (N : Nat) where
  atom : PrimeFinAtom N
  same : sameIdeal base atom.beta
end Ch10
end QseriesFormalization


