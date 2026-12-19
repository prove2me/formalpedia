-- Prove2me | Definitions.hex_c2.hex_5a.Def_YuQ9_Cert_Poly3DSOS
-- name    : YuQ9_Cert_Poly3DSOS
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T18:37:13.862912+00:00
-- url     : https://prove2.me/theorems/c25a3f17-0ead-587c-aeeb-ad8630bc35d2
-- title:
--   YuQ9.Cert.Poly3DSOS: verbatim lift of upstream YuQ9/Cert/Poly3DSOS.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Poly3DSOS.lean into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and the body is otherwise byte-identical to upstream: 10 public constants. The whole transitive import closure was checked for duplicate public constants, populated namespaces and name coverage before submission. Part of the YuQ9 downstream lane.

import Definitions.hex_bf.hex_9e.Def_YuQ9_Cert_Poly3DDefs

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DSOS`: Pure-`Init` Packed 5-Block 3D Putinar/SOS Evaluator

Pure Lean 4 core (**ZERO Mathlib imports**). Evaluates the five Newton-polytope SOS blocks
(`Q₀`, `Q_s`, `Q_{uv}`, `Q_{vw}`, `Q_{wu}`) at Kronecker point `(u, v, w) = (1, 2^B, 2^(9B))`
directly from base-`2^W` biased packed integer squares, using hoisted `sAB^4`/`sAB^8`
accumulators (6 big-int muls per `Q₀` square, 3 per `Q_s` square, 1 per 2D square).
-/

namespace YuQ9.Cert.Poly3D

/-- Unpack one biased lane from `x` and advance `x >>> W`. -/
@[inline] def nextLane (x mask half W : Nat) : Int × Nat :=
  (Int.sub (Int.ofNat (Nat.land x mask)) (Int.ofNat half), Nat.shiftRight x W)

/-! ## Block `Q₀` (Multiplier `1`, 25 Basis Monomials) -/

/-- Flat accumulator for `Q₀`: 5 full deg-8 slots (`s^0..s^4`), 6 mid deg-4 slots (`s^3..s^8`),
7 scalar deg-0 slots (`s^6..s^12`), plus `Nat` majorant accumulator. -/
structure AccQ0 where
  f0   : Int
  f1   : Int
  f2   : Int
  f3   : Int
  f4   : Int
  m3   : Int
  m4   : Int
  m5   : Int
  m6   : Int
  m7   : Int
  m8   : Int
  sc6  : Int
  sc7  : Int
  sc8  : Int
  sc9  : Int
  sc10 : Int
  sc11 : Int
  sc12 : Int
  maj  : Nat

def zeroAccQ0 : AccQ0 := ⟨0,0,0,0,0, 0,0,0,0,0,0, 0,0,0,0,0,0,0, 0⟩

/-- Add one packed `Q₀` square (25 lanes) into `AccQ0` (6 big-int muls). -/
def stepQ0 (ctx : Ctx2D) (W mask half : Nat) (acc : AccQ0) (sq : Q0Sq) : AccQ0 :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B3 := Nat.add B2 B; let B4 := Nat.add B2 B2
  let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9; let B9_4 := Nat.add B9_2 B9_2
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, x) := nextLane x mask half W
  let (c10, x) := nextLane x mask half W
  let (c11, x) := nextLane x mask half W
  let (c12, x) := nextLane x mask half W
  let (c13, x) := nextLane x mask half W
  let (c14, x) := nextLane x mask half W
  let (c15, x) := nextLane x mask half W
  let (c16, x) := nextLane x mask half W
  let (c17, x) := nextLane x mask half W
  let (c18, x) := nextLane x mask half W
  let (c19, x) := nextLane x mask half W
  let (c20, x) := nextLane x mask half W
  let (c21, x) := nextLane x mask half W
  let (c22, x) := nextLane x mask half W
  let (c23, x) := nextLane x mask half W
  let (c24, _) := nextLane x mask half W
  let sA := Nat.add
    (Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
      (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5)) (Nat.add (Int.natAbs c6) (Int.natAbs c7))))
    (Nat.add
      (Nat.add (Nat.add (Int.natAbs c8) (Int.natAbs c9)) (Nat.add (Int.natAbs c10) (Int.natAbs c11)))
      (Nat.add (Nat.add (Int.natAbs c12) (Int.natAbs c13)) (Int.natAbs c14)))
  let sB := Nat.add
    (Nat.add (Nat.add (Int.natAbs c15) (Int.natAbs c16)) (Nat.add (Int.natAbs c17) (Int.natAbs c18)))
    (Nat.add (Nat.add (Int.natAbs c19) (Int.natAbs c20))
      (Nat.add (Nat.add (Int.natAbs c21) (Int.natAbs c22)) (Nat.add (Int.natAbs c23) (Int.natAbs c24))))
  let sTot := Nat.add sA sB
  let maj' := Nat.add acc.maj (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B)
  let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B2)
  let d3 := Int.add
    (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B B9_2)))
    (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
  let d4 := Int.add
    (Int.add (intShiftL c10 B9_4) (intShiftL c11 (Nat.add B B9_3)))
    (Int.add (Int.add (intShiftL c12 (Nat.add B2 B9_2)) (intShiftL c13 (Nat.add B3 B9))) (intShiftL c14 B4))
  let p0H := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3)) d4
  let p1L := Int.add (Int.add (mulSAB ctx c15) (intShiftL c21 B)) (intShiftL c22 B9)
  let p1H := mulSAB3 ctx p1L
  let p2L := Int.add (Int.add (mulSAB ctx c16) (intShiftL c23 B)) (intShiftL c24 B9)
  let p2H := mulSAB3 ctx p2L
  let dI := Int.ofNat sq.d
  let d2I := Int.add dI dI
  let p00 := Int.mul p0H p0H
  let p01 := Int.mul p0H p1H
  let p02 := Int.mul p0H p2H
  let p11 := Int.mul p1H p1H
  let p12 := Int.mul p1H p2H
  let p22 := Int.mul p2H p2H
  let f0' := Int.add acc.f0 (Int.mul dI p00)
  let f1' := Int.add acc.f1 (Int.mul d2I p01)
  let f2' := Int.add acc.f2 (Int.mul dI (Int.add (Int.add p02 p02) p11))
  let f3' := Int.add acc.f3 (Int.mul d2I p12)
  let f4' := Int.add acc.f4 (Int.mul dI p22)
  let k3 := c17; let k4 := c18; let k5 := c19; let k6 := c20
  let m3' := Int.add acc.m3 (Int.mul d2I (Int.mul k3 p0H))
  let m4' := Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 p0H) (Int.mul k3 p1H)))
  let m5' := Int.add acc.m5 (Int.mul d2I (Int.add (Int.add (Int.mul k5 p0H) (Int.mul k4 p1H)) (Int.mul k3 p2H)))
  let m6' := Int.add acc.m6 (Int.mul d2I (Int.add (Int.add (Int.mul k6 p0H) (Int.mul k5 p1H)) (Int.mul k4 p2H)))
  let m7' := Int.add acc.m7 (Int.mul d2I (Int.add (Int.mul k6 p1H) (Int.mul k5 p2H)))
  let m8' := Int.add acc.m8 (Int.mul d2I (Int.mul k6 p2H))
  let sc6'  := Int.add acc.sc6  (Int.mul dI (Int.mul k3 k3))
  let sc7'  := Int.add acc.sc7  (Int.mul d2I (Int.mul k3 k4))
  let sc8'  := Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4)))
  let sc9'  := Int.add acc.sc9  (Int.mul d2I (Int.add (Int.mul k3 k6) (Int.mul k4 k5)))
  let sc10' := Int.add acc.sc10 (Int.mul dI (Int.add (Int.mul 2 (Int.mul k4 k6)) (Int.mul k5 k5)))
  let sc11' := Int.add acc.sc11 (Int.mul d2I (Int.mul k5 k6))
  let sc12' := Int.add acc.sc12 (Int.mul dI (Int.mul k6 k6))
  ⟨f0', f1', f2', f3', f4', m3', m4', m5', m6', m7', m8',
   sc6', sc7', sc8', sc9', sc10', sc11', sc12', maj'⟩

/-- Evaluate all `Q₀` squares into a degree-8 `Vec13` plus majorant `6561 * ∑ d (∑|p|)²`. -/
def evalQ0List (ctx : Ctx2D) (W mask half : Nat) (sqs : List Q0Sq) : Vec13 × Nat :=
  let a := sqs.foldl (stepQ0 ctx W mask half) zeroAccQ0
  let v : Vec13 :=
    ⟨a.f0,
     a.f1,
     a.f2,
     Int.add a.f3 (mulSAB4 ctx a.m3),
     Int.add a.f4 (mulSAB4 ctx a.m4),
     mulSAB4 ctx a.m5,
     Int.add (mulSAB4 ctx a.m6) (mulSAB8 ctx a.sc6),
     Int.add (mulSAB4 ctx a.m7) (mulSAB8 ctx a.sc7),
     Int.add (mulSAB4 ctx a.m8) (mulSAB8 ctx a.sc8),
     mulSAB8 ctx a.sc9,
     mulSAB8 ctx a.sc10,
     mulSAB8 ctx a.sc11,
     mulSAB8 ctx a.sc12⟩
  (v, Nat.mul 6561 a.maj)

/-! ## Block `Q_s` (Multiplier `1 - s^2`, 13 Basis Monomials) -/

/-- Flat accumulator for `Q_s` (before `(1 - s^2)` multiplication): `s^0..s^10`. -/
structure AccQs where
  u0   : Int
  u1   : Int
  u2   : Int
  m2   : Int
  m3   : Int
  m4   : Int
  m5   : Int
  m6   : Int
  sc4  : Int
  sc5  : Int
  sc6  : Int
  sc7  : Int
  sc8  : Int
  sc9  : Int
  sc10 : Int
  maj  : Nat

def zeroAccQs : AccQs := ⟨0,0,0, 0,0,0,0,0, 0,0,0,0,0,0,0, 0⟩

/-- Add one packed `Q_s` square (13 lanes) into `AccQs` (3 big-int muls). -/
def stepQs (ctx : Ctx2D) (W mask half : Nat) (acc : AccQs) (sq : QsSq) : AccQs :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B9_2 := Nat.add B9 B9
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, x) := nextLane x mask half W
  let (c10, x) := nextLane x mask half W
  let (c11, x) := nextLane x mask half W
  let (c12, _) := nextLane x mask half W
  let sA := Nat.add (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
    (Nat.add (Int.natAbs c4) (Int.natAbs c5))
  let sB := Nat.add (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9)))
    (Nat.add (Nat.add (Int.natAbs c10) (Int.natAbs c11)) (Int.natAbs c12))
  let sTot := Nat.add sA sB
  let maj' := Nat.add acc.maj (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B) (intShiftL c2 B9)
  let d2 := Int.add (Int.add (intShiftL c3 B2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B9_2)
  let r0L := Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2
  let r0H := mulSAB2 ctx r0L
  let r1L := Int.add (Int.add (mulSAB ctx c6) (intShiftL c11 B)) (intShiftL c12 B9)
  let r1H := mulSAB3 ctx r1L
  let dI := Int.ofNat sq.d
  let d2I := Int.add dI dI
  let r00 := Int.mul r0H r0H
  let r01 := Int.mul r0H r1H
  let r11 := Int.mul r1H r1H
  let u0' := Int.add acc.u0 (Int.mul dI r00)
  let u1' := Int.add acc.u1 (Int.mul d2I r01)
  let u2' := Int.add acc.u2 (Int.mul dI r11)
  let k2 := c7; let k3 := c8; let k4 := c9; let k5 := c10
  let m2' := Int.add acc.m2 (Int.mul d2I (Int.mul k2 r0H))
  let m3' := Int.add acc.m3 (Int.mul d2I (Int.add (Int.mul k3 r0H) (Int.mul k2 r1H)))
  let m4' := Int.add acc.m4 (Int.mul d2I (Int.add (Int.mul k4 r0H) (Int.mul k3 r1H)))
  let m5' := Int.add acc.m5 (Int.mul d2I (Int.add (Int.mul k5 r0H) (Int.mul k4 r1H)))
  let m6' := Int.add acc.m6 (Int.mul d2I (Int.mul k5 r1H))
  let sc4'  := Int.add acc.sc4  (Int.mul dI (Int.mul k2 k2))
  let sc5'  := Int.add acc.sc5  (Int.mul d2I (Int.mul k2 k3))
  let sc6'  := Int.add acc.sc6  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k2 k4)) (Int.mul k3 k3)))
  let sc7'  := Int.add acc.sc7  (Int.mul d2I (Int.add (Int.mul k2 k5) (Int.mul k3 k4)))
  let sc8'  := Int.add acc.sc8  (Int.mul dI (Int.add (Int.mul 2 (Int.mul k3 k5)) (Int.mul k4 k4)))
  let sc9'  := Int.add acc.sc9  (Int.mul d2I (Int.mul k4 k5))
  let sc10' := Int.add acc.sc10 (Int.mul dI (Int.mul k5 k5))
  ⟨u0', u1', u2', m2', m3', m4', m5', m6', sc4', sc5', sc6', sc7', sc8', sc9', sc10', maj'⟩

/-- Evaluate all `Q_s` squares multiplied by `(1 - s^2)` into a degree-8 `Vec13`,
plus majorant `2 * 6561 * ∑ d (∑|p|)²`. -/
def evalQsList (ctx : Ctx2D) (W mask half : Nat) (sqs : List QsSq) : Vec13 × Nat :=
  let a := sqs.foldl (stepQs ctx W mask half) zeroAccQs
  let U0  := a.u0
  let U1  := a.u1
  let U2  := Int.add a.u2 (mulSAB4 ctx a.m2)
  let U3  := mulSAB4 ctx a.m3
  let U4  := Int.add (mulSAB4 ctx a.m4) (mulSAB8 ctx a.sc4)
  let U5  := Int.add (mulSAB4 ctx a.m5) (mulSAB8 ctx a.sc5)
  let U6  := Int.add (mulSAB4 ctx a.m6) (mulSAB8 ctx a.sc6)
  let U7  := mulSAB8 ctx a.sc7
  let U8  := mulSAB8 ctx a.sc8
  let U9  := mulSAB8 ctx a.sc9
  let U10 := mulSAB8 ctx a.sc10
  let v : Vec13 :=
    ⟨U0, U1,
     Int.sub U2 U0, Int.sub U3 U1, Int.sub U4 U2, Int.sub U5 U3,
     Int.sub U6 U4, Int.sub U7 U5, Int.sub U8 U6, Int.sub U9 U7,
     Int.sub U10 U8, Int.neg U9, Int.neg U10⟩
  (v, Nat.mul 13122 a.maj)

/-! ## Pure-2D Blocks `Q_{uv}`, `Q_{vw}`, `Q_{wu}` (10 Basis Monomials) -/

/-- Add one packed 2D degree-3 square (10 lanes) into `(accVal, accMaj)` (1 big-int mul). -/
def stepQ2D (ctx : Ctx2D) (W mask half : Nat) (acc : Int × Nat) (sq : Q2DSq) : Int × Nat :=
  let B := ctx.B; let B9 := ctx.B9
  let B2 := Nat.add B B; let B3 := Nat.add B2 B
  let B9_2 := Nat.add B9 B9; let B9_3 := Nat.add B9_2 B9
  let (c0, x) := nextLane sq.packed mask half W
  let (c1, x) := nextLane x mask half W
  let (c2, x) := nextLane x mask half W
  let (c3, x) := nextLane x mask half W
  let (c4, x) := nextLane x mask half W
  let (c5, x) := nextLane x mask half W
  let (c6, x) := nextLane x mask half W
  let (c7, x) := nextLane x mask half W
  let (c8, x) := nextLane x mask half W
  let (c9, _) := nextLane x mask half W
  let sTot := Nat.add
    (Nat.add (Nat.add (Int.natAbs c0) (Int.natAbs c1)) (Nat.add (Int.natAbs c2) (Int.natAbs c3)))
    (Nat.add (Nat.add (Int.natAbs c4) (Int.natAbs c5))
      (Nat.add (Nat.add (Int.natAbs c6) (Int.natAbs c7)) (Nat.add (Int.natAbs c8) (Int.natAbs c9))))
  let maj' := Nat.add acc.2 (Nat.mul sq.d (Nat.mul sTot sTot))
  let d1 := Int.add (intShiftL c1 B9) (intShiftL c2 B)
  let d2 := Int.add (Int.add (intShiftL c3 B9_2) (intShiftL c4 (Nat.add B B9))) (intShiftL c5 B2)
  let d3 := Int.add
    (Int.add (intShiftL c6 B9_3) (intShiftL c7 (Nat.add B B9_2)))
    (Int.add (intShiftL c8 (Nat.add B2 B9)) (intShiftL c9 B3))
  let pH := Int.add (mulSAB ctx (Int.add (mulSAB ctx (Int.add (mulSAB ctx c0) d1)) d2)) d3
  let val' := Int.add acc.1 (Int.mul (Int.ofNat sq.d) (Int.mul pH pH))
  (val', maj')

/-- Evaluate a list of 2D degree-3 squares into `(∑ d · pH², 729 * ∑ d (∑|p|)²)`. -/
def evalQ2DList (ctx : Ctx2D) (W mask half : Nat) (sqs : List Q2DSq) : Int × Nat :=
  let (v, m) := sqs.foldl (stepQ2D ctx W mask half) (0, 0)
  (v, Nat.mul 729 m)

end YuQ9.Cert.Poly3D


