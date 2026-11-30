-- Prove2me | Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
-- name    : QseriesFormalization_Ch10_SignCoherence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:54:00.207138+00:00
-- url     : https://prove2.me/theorems/fd1977d9-bfa9-518a-a7a5-3e1b06275a67
-- title:
--   Ch10 Sign Coherence
-- statement:
--   Definitions and structural lemmas for Ch10 Sign Coherence, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SignCoherence.lean

import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def conjAtom (p : Int × Int) : Int × Int := (p.2 / 2, 2 * p.1)
def phiF4 : ZMod 2 × ZMod 2 := (0, 1)
end Ch10
end QseriesFormalization


