-- Prove2me | Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
-- name    : QseriesFormalization_Ch10_OneAtom
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:45:14.940843+00:00
-- url     : https://prove2.me/theorems/b1e08831-bc3c-5734-b23e-3065e8195c1a
-- title:
--   Ch10 One Atom
-- statement:
--   Definitions and structural lemmas for Ch10 One Atom, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_OneAtom.lean

import Definitions.hex_6b.hex_81.Def_QseriesFormalization_Ch10_ConeRecognition
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def epsInvMul (x : PhiInt) : PhiInt :=
  ⟨2 * x.a - x.b, -x.a + x.b⟩
def epsNatMul : Nat → PhiInt → PhiInt
  | 0, x => x
  | n + 1, x => epsMul (epsNatMul n x)
def epsInvNatMul : Nat → PhiInt → PhiInt
  | 0, x => x
  | n + 1, x => epsInvMul (epsInvNatMul n x)
def epsZPowMul : Int → PhiInt → PhiInt
  | Int.ofNat n, x => epsNatMul n x
  | Int.negSucc n, x => epsInvNatMul (n + 1) x
def sameIdeal (x y : PhiInt) : Prop :=
  ∃ (m : Int) (negative : Bool),
    y = match negative with
      | false => epsZPowMul m x
      | true => -(epsZPowMul m x)
def SameWindowSign (x : PhiInt) : Prop :=
  (0 < Tr x ∧ 0 < windowComp x) ∨
  (Tr x < 0 ∧ windowComp x < 0)
def OppositeWindowSign (x : PhiInt) : Prop :=
  (0 < Tr x ∧ windowComp x < 0) ∨
  (Tr x < 0 ∧ 0 < windowComp x)
def ForwardMixed (x : PhiInt) : Prop :=
  (0 < Tr x ∧ windowComp x < 0 ∧ 0 < Tr x + windowComp x) ∨
  (Tr x < 0 ∧ 0 < windowComp x ∧ Tr x + windowComp x < 0)
def BackwardMixed (x : PhiInt) : Prop :=
  (Tr x < 0 ∧ 0 < windowComp x ∧ 0 < Tr x + windowComp x) ∨
  (0 < Tr x ∧ windowComp x < 0 ∧ Tr x + windowComp x < 0)
end Ch10
end QseriesFormalization


