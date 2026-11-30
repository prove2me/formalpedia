-- Prove2me | Definitions.hex_fa.hex_35.Def_PalomarQseriesPrimeCoefficients_Public
-- name    : PalomarQseriesPrimeCoefficients_Public
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T18:45:17.24322+00:00
-- url     : https://prove2.me/theorems/fa354786-db08-426a-b0e5-e1358caa8c76
-- title:
--   Public
-- statement:
--   Definitions and structural lemmas for Public, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/PalomarQseriesPrimeCoefficients/Public.lean

import Mathlib
set_option autoImplicit true
namespace PalomarQseriesPrimeCoefficients
noncomputable section
def triZ (r : Int) : Int := r * (r + 1) / 2
def E (k r : Int) : Int :=
  2 * k ^ 2 + k + 3 * k * r + triZ r
def negOnePowInt (n : Int) : Int :=
  if n % 2 = 0 then 1 else -1
def ACoeff (N : Nat) : Int :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun p => E (↑p.1) (↑p.2) = ↑N)).sum
    (fun p => -negOnePowInt (↑p.2))
def DCoeff (N : Nat) : Int :=
  ((Finset.range (N + 1) ×ˢ Finset.range (2 * N + 2)).filter
    (fun p => E (-(↑p.1 + 1)) (-(↑p.2 + 1)) = ↑N)).sum
    (fun p => negOnePowInt (-(↑p.2 + 1)))
def BCoeff (N : Nat) : Int := DCoeff N + ACoeff N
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
def eps : PhiInt := ⟨1, 1⟩
end PhiInt
def toF4 (x : PhiInt) : ZMod 2 × ZMod 2 :=
  (↑x.a, ↑x.b)
def discreteLog (x : ZMod 2 × ZMod 2) : ZMod 3 :=
  if x = (1, 0) then 0
  else if x = (1, 1) then 1
  else if x = (0, 1) then 2
  else 0
structure SectorCert (x : PhiInt) where
  δ : ZMod 3
def lambdaOf (x : PhiInt) : ZMod 3 := discreteLog (toF4 x)
def iotaCert (x : PhiInt) (c : SectorCert x) : ZMod 3 :=
  c.δ - lambdaOf x
def Tr (x : PhiInt) : Int := 2 * x.a + x.b
def windowComp (x : PhiInt) : Int := x.b - 3 * x.a
def epsMul (x : PhiInt) : PhiInt :=
  ⟨x.a + x.b, x.a + 2 * x.b⟩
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
structure GeometricSectorCert (x : PhiInt) where
  lift : Int
  normalized : SameWindowSign (epsZPowMul (-lift) x)
def GeometricSectorCert.toSectorCert {x : PhiInt}
    (c : GeometricSectorCert x) : SectorCert x :=
  ⟨(c.lift : ZMod 3)⟩
end
end PalomarQseriesPrimeCoefficients


