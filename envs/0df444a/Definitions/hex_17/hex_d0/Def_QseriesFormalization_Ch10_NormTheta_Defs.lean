-- Prove2me | Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
-- name    : QseriesFormalization_Ch10_NormTheta_Defs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T18:45:09.590919+00:00
-- url     : https://prove2.me/theorems/17d052f2-6a66-5dc0-b24f-e81d26cb4fa1
-- title:
--   Ch10 Norm Theta Defs
-- statement:
--   Definitions and structural lemmas for Ch10 Norm Theta Defs, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Defs.lean

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
@[ext]
structure PhiInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr
namespace PhiInt
instance : Zero PhiInt := ⟨⟨0, 0⟩⟩
instance : One PhiInt := ⟨⟨1, 0⟩⟩
instance : Add PhiInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg PhiInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub PhiInt := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩
instance : Mul PhiInt :=
  ⟨fun x y =>
    ⟨x.a * y.a + x.b * y.b,
     x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
def norm (x : PhiInt) : Int := x.a ^ 2 + x.a * x.b - x.b ^ 2
def star (x : PhiInt) : PhiInt := ⟨x.a + x.b, -x.b⟩
def phi : PhiInt := ⟨0, 1⟩
def sqrt5 : PhiInt := ⟨-1, 2⟩
def eps : PhiInt := ⟨1, 1⟩
end PhiInt
def Q (k r : Int) : Int :=
  4 * k ^ 2 + 2 * k + r ^ 2 + (6 * k + 1) * r
def triZ (r : Int) : Int := r * (r + 1) / 2
def E (k r : Int) : Int :=
  2 * k ^ 2 + k + 3 * k * r + triZ r
def beta (k r : Int) : PhiInt :=
  ⟨r - 2 * k, 4 * k + 3 * r + 1⟩
def InL (x : PhiInt) : Prop :=
  10 ∣ x.b - 3 * x.a - 1
def InL0 (x : PhiInt) : Prop :=
  10 ∣ x.b - 3 * x.a
def InACone (k r : Int) : Prop := 0 ≤ k ∧ 0 ≤ r
instance (k r : Int) : Decidable (InACone k r) :=
  show Decidable (0 ≤ k ∧ 0 ≤ r) from inferInstance
def InDCone (k r : Int) : Prop := k < 0 ∧ r < 0
instance (k r : Int) : Decidable (InDCone k r) :=
  show Decidable (k < 0 ∧ r < 0) from inferInstance
def negOnePowInt (n : Int) : Int :=
  if n % 2 = 0 then 1 else -1
def epsMul (x : PhiInt) : PhiInt :=
  ⟨x.a + x.b, x.a + 2 * x.b⟩
def eps6Mul (x : PhiInt) : PhiInt :=
  ⟨89 * x.a + 144 * x.b, 144 * x.a + 233 * x.b⟩
def c_2sqrt5 : PhiInt := ⟨-2, 4⟩
def BWeight (k r : Int) : Int :=
  if InACone k r then -negOnePowInt r
  else if InDCone k r then negOnePowInt r
  else 0
def HMExp (k r : Int) : Int :=
  triZ r + 3 * r * k + 2 * k ^ 2 + k
def ACoeff (N : Nat) : Int :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun p => E (↑p.1) (↑p.2) = ↑N)).sum
    (fun p => -negOnePowInt (↑p.2))
def DCoeff (N : Nat) : Int :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun p => E (-(↑p.1 + 1)) (-(↑p.2 + 1)) = ↑N)).sum
    (fun p => negOnePowInt (-(↑p.2 + 1)))
def BCoeff (N : Nat) : Int := DCoeff N + ACoeff N
end Ch10
end QseriesFormalization


