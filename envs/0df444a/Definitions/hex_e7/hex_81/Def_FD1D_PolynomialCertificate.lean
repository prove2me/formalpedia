-- Prove2me | Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
-- name    : FD1D_PolynomialCertificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:39:35.759394+00:00
-- url     : https://prove2.me/theorems/e7814fd8-9ed4-4f66-b070-a4e8291d21b7
-- title:
--   Polynomial Certificate
-- statement:
--   Definitions and structural lemmas for Polynomial Certificate, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean

import Mathlib
set_option autoImplicit true
namespace FD1D
namespace BellmanCertificate
structure DPoly (R : Type) where
  coeffs : List R
deriving DecidableEq, Repr
namespace DPoly
def const (a : R) : DPoly R := ⟨[a]⟩
def addCoeffs [Add R] : List R → List R → List R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addCoeffs p q
def neg [Neg R] (p : DPoly R) : DPoly R :=
  ⟨p.coeffs.map (-·)⟩
def add [Add R] (p q : DPoly R) : DPoly R :=
  ⟨addCoeffs p.coeffs q.coeffs⟩
def scale [Mul R] (a : R) (p : DPoly R) : DPoly R :=
  ⟨p.coeffs.map (a * ·)⟩
def mulCoeffs [Zero R] [Add R] [Mul R] : List R → List R → List R
  | [], _ => []
  | a :: p, q =>
      addCoeffs (q.map (a * ·)) (0 :: mulCoeffs p q)
def mul [Zero R] [Add R] [Mul R] (p q : DPoly R) : DPoly R :=
  ⟨mulCoeffs p.coeffs q.coeffs⟩
def pow [Zero R] [One R] [Add R] [Mul R] (p : DPoly R) : ℕ → DPoly R
  | 0 => const 1
  | n + 1 => mul (pow p n) p
instance [Zero R] : Zero (DPoly R) := ⟨⟨[]⟩⟩
instance [One R] : One (DPoly R) := ⟨const 1⟩
instance [Add R] : Add (DPoly R) := ⟨add⟩
instance [Neg R] : Neg (DPoly R) := ⟨neg⟩
instance [Sub R] [Neg R] [Add R] : Sub (DPoly R) := ⟨fun p q => p + -q⟩
instance [Zero R] [Add R] [Mul R] : Mul (DPoly R) := ⟨mul⟩
instance [Zero R] [One R] [Add R] [Mul R] : Pow (DPoly R) Nat := ⟨pow⟩
instance (n : ℕ) [OfNat R (n + 2)] : OfNat (DPoly R) (n + 2) :=
  ⟨const (OfNat.ofNat (n + 2))⟩
def X [Zero R] [One R] : DPoly R := ⟨[0, 1]⟩
def evalCoeffs [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) : List R → S
  | [] => 0
  | a :: p => f a + x * evalCoeffs f x p
def eval [Zero S] [Add S] [Mul S]
    (f : R → S) (x : S) (p : DPoly R) : S :=
  evalCoeffs f x p.coeffs
end DPoly
abbrev Poly3 := DPoly (DPoly (DPoly ℤ))
def U : Poly3 := DPoly.X
def V : Poly3 := DPoly.const DPoly.X
def Z : Poly3 := DPoly.const (DPoly.const DPoly.X)
def eval1 (p : DPoly ℤ) (z : ℝ) : ℝ :=
  DPoly.eval (fun c : ℤ => (c : ℝ)) z p
def eval2 (p : DPoly (DPoly ℤ)) (v z : ℝ) : ℝ :=
  DPoly.eval (fun q => eval1 q z) v p
def eval3 (p : Poly3) (u v z : ℝ) : ℝ :=
  DPoly.eval (fun q => eval2 q v z) u p
def bellmanAt (s r v : Poly3) : Poly3 :=
  let A := 1 + v
  let S := s + 2
  let BB := s + 1
  let C := s + r
  let M := s + 2 + 2 * v
  let W0 := s * A * v
  let dB := BB ^ 3 + 7 * C ^ 3
  let dM := M ^ 3 + 7 * C ^ 3
  let bp :=
    -2 * BB ^ 2 * r ^ 2 + (4 * BB ^ 2 - BB * C) * r +
      3 * C ^ 2 - 4 * BB * C
  let bc :=
    -M ^ 2 * (r ^ 2 * S + 4 * W0) +
      M * (4 * M - C) * (r * A * S + 2 * W0) +
      2 * C * (3 * C - 4 * M) * (A ^ 2 * S + W0)
  600 * BB ^ 5 * M ^ 4 * C * (r * A * S + 2 * W0) +
    25 * BB ^ 5 * dM * bc -
    50 * S * M ^ 5 * dB * bp -
    12 * BB ^ 5 * M ^ 5 * (S * (A ^ 2 - 1) + W0)
def projectiveBellmanAt (den s num v : Poly3) : Poly3 :=
  let A := 1 + v
  let S := s + 2
  let BB := s + 1
  let C := den * s + num
  let M := s + 2 + 2 * v
  let W0 := s * A * v
  let dB := den ^ 3 * BB ^ 3 + 7 * C ^ 3
  let dM := den ^ 3 * M ^ 3 + 7 * C ^ 3
  let bp :=
    -2 * BB ^ 2 * num ^ 2 +
      (4 * den * BB ^ 2 - BB * C) * num +
      3 * C ^ 2 - 4 * den * BB * C
  let bc :=
    -M ^ 2 * (num ^ 2 * S + 4 * den ^ 2 * W0) +
      M * (4 * den * M - C) * (num * A * S + 2 * den * W0) +
      2 * C * (3 * C - 4 * den * M) * (A ^ 2 * S + W0)
  600 * den ^ 3 * BB ^ 5 * M ^ 4 * C *
      (num * A * S + 2 * den * W0) +
    25 * BB ^ 5 * dM * bc -
    50 * S * M ^ 5 * dB * bp -
    12 * den ^ 5 * BB ^ 5 * M ^ 5 * (S * (A ^ 2 - 1) + W0)
def bellmanRealAt (s r v : ℝ) : ℝ :=
  let A := 1 + v
  let S := s + 2
  let BB := s + 1
  let C := s + r
  let M := s + 2 + 2 * v
  let W0 := s * A * v
  let dB := BB ^ 3 + 7 * C ^ 3
  let dM := M ^ 3 + 7 * C ^ 3
  let bp :=
    -2 * BB ^ 2 * r ^ 2 + (4 * BB ^ 2 - BB * C) * r +
      3 * C ^ 2 - 4 * BB * C
  let bc :=
    -M ^ 2 * (r ^ 2 * S + 4 * W0) +
      M * (4 * M - C) * (r * A * S + 2 * W0) +
      2 * C * (3 * C - 4 * M) * (A ^ 2 * S + W0)
  600 * BB ^ 5 * M ^ 4 * C * (r * A * S + 2 * W0) +
    25 * BB ^ 5 * dM * bc -
    50 * S * M ^ 5 * dB * bp -
    12 * BB ^ 5 * M ^ 5 * (S * (A ^ 2 - 1) + W0)
def projectiveBellmanRealAt (den s num v : ℝ) : ℝ :=
  let A := 1 + v
  let S := s + 2
  let BB := s + 1
  let C := den * s + num
  let M := s + 2 + 2 * v
  let W0 := s * A * v
  let dB := den ^ 3 * BB ^ 3 + 7 * C ^ 3
  let dM := den ^ 3 * M ^ 3 + 7 * C ^ 3
  let bp :=
    -2 * BB ^ 2 * num ^ 2 +
      (4 * den * BB ^ 2 - BB * C) * num +
      3 * C ^ 2 - 4 * den * BB * C
  let bc :=
    -M ^ 2 * (num ^ 2 * S + 4 * den ^ 2 * W0) +
      M * (4 * den * M - C) * (num * A * S + 2 * den * W0) +
      2 * C * (3 * C - 4 * den * M) * (A ^ 2 * S + W0)
  600 * den ^ 3 * BB ^ 5 * M ^ 4 * C *
      (num * A * S + 2 * den * W0) +
    25 * BB ^ 5 * dM * bc -
    50 * S * M ^ 5 * dB * bp -
    12 * den ^ 5 * BB ^ 5 * M ^ 5 * (S * (A ^ 2 - 1) + W0)
def chartPlus : Poly3 :=
  projectiveBellmanAt (2 * (1 + U)) (2 * V + Z) U V
def chartOne : Poly3 :=
  bellmanAt (2 * U + 2 * V + Z) (-U) (U + V)
def chartTwo : Poly3 :=
  bellmanAt (2 * U + 2 * V + Z) (-2 * U - V) (U + V)
def chartThree : Poly3 :=
  bellmanAt (U + 2 * V + Z) (-U - 2 * V) V
def chartEndpoint : Poly3 :=
  projectiveBellmanAt 2 (2 * V + Z) 1 V
def allNonnegative1 (p : DPoly ℤ) : Bool :=
  p.coeffs.all fun c => decide (0 ≤ c)
def allNonnegative2 (p : DPoly (DPoly ℤ)) : Bool :=
  p.coeffs.all allNonnegative1
def allNonnegative3 (p : Poly3) : Bool :=
  p.coeffs.all allNonnegative2
def nonzeroCount1 (p : DPoly ℤ) : Nat :=
  p.coeffs.countP (· ≠ 0)
def nonzeroCount2 (p : DPoly (DPoly ℤ)) : Nat :=
  (p.coeffs.map nonzeroCount1).sum
def nonzeroCount3 (p : Poly3) : Nat :=
  (p.coeffs.map nonzeroCount2).sum
end BellmanCertificate
end FD1D


