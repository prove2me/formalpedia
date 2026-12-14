-- Prove2me | Definitions.hex_cd.hex_d0.Def_Esgk_ShellCheck
-- name    : Esgk_ShellCheck
-- status  : Definition
-- author  : @mysticflounder
-- created : 2026-12-14T06:42:59.940262+00:00
-- url     : https://prove2.me/theorems/cdd0d59f-5aad-54ed-afd9-e91897e3c73b
-- title:
--   Integer checks for weighted equal-radius shells
-- statement:
--   A shell consists of the points at one prescribed distance from a center. The predicate $\mathrm{Valid}$ asks for compatible weights and a checked row for each of nine radial cells and 180 distance bins. A row bounds the arm charges, base discounts and moment terms for zero to three neighbors. All geometric comparisons in the checker use integer arithmetic.
-- source:
--   A weighted count of equal-radius neighborhoods for Erdős 98 (December 2026). Lean formalization by Adam McKenna. Lean declarations Esgk.ShellBalance.Valid and Esgk.ShellBalance.Covers.

/-
Copyright (c) 2026 Adam McKenna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam McKenna
-/
import Mathlib.Data.Int.Basic

/-! Data structures and integer checks for the weighted shell certificate.
The directed adjustment and the arm sum carry a bias of 10⁸. -/

namespace Esgk.ShellBalance

structure Weights where
  w : Nat → Nat → Nat → Nat
  f : Nat → Nat → Nat → Nat
  y : Nat → Nat

structure Row where
  lo : Nat → Nat
  hi : Nat → Nat
  up : Nat → Nat
  dn : Nat → Nat
  arm : Nat → Nat
  idx : Nat → Nat → Bool → Nat
  base : Nat → Nat → Bool → Nat
  budget : Nat → Nat

def possible (j i k : Nat) : Bool :=
  Nat.ble (63 + 3*j) (66 + 3*k + (i+1)) &&
  Nat.ble (63 + 3*k) (66 + 3*j + (i+1)) &&
  Nat.ble i (132 + 3*(j+k))

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n

def perLeaf (j i : Nat) (f : Nat → Bool) : Bool :=
  every (fun k => !(possible j i k) || f k) 9

/-- Check the directed flow in its biased representation and compare adjacent entries
only within each array's range. -/
def weightsOK (w : Weights) : Bool :=
  every (fun i => Nat.ble (w.y i) (w.y (i + 1))) 100 &&
    every (fun j => every (fun k =>
      every (fun i => Nat.beq (w.w j k i) (w.w k j i) &&
        Nat.beq (w.f j k i + w.f k j i) 200000000) 180 &&
      every (fun i => Nat.ble (w.w j k (i + 1)) (w.w j k i)) 179) 9) 9

/-- Check each ordered choice of leaf bins and each choice of relative sides. -/
def costOK (j i : Nat) (u : Row) : Bool :=
  perLeaf j i fun k =>
    Nat.ble (u.arm k) (u.budget 1) &&
    perLeaf j i fun l =>
      let arms := Nat.add (u.arm k) (u.arm l)
      let pair x := Nat.ble arms (Nat.add (u.budget 2) (u.base k l x))
      pair false && pair true &&
      perLeaf j i fun m =>
        let arms := Nat.add arms (u.arm m)
        let triple x y := Nat.ble arms
          (Nat.add (Nat.add (Nat.add (u.budget 3) (u.base k l x))
            (u.base k m y)) (u.base l m (x == y)))
        triple false false && triple false true && triple true false && triple true true

def bisCorner (x y i hi : ℕ) : Bool :=
  Nat.ble (10*x*x + 1) (10*y*y + 18*i*(hi+1))

def lineCorner (x y z lo : ℕ) : Bool :=
  let X := x*x
  let Y := y*y
  let Z := z*z
  Nat.ble (324*Z*lo*lo + 100*(Z*Z + X*X + Y*Y)) (200*((X+Y)*Z + X*Y))

def lineCorners (al ah bl bh i lo : ℕ) : Bool :=
  lineCorner al bl i lo && lineCorner al bl (i+1) lo &&
  lineCorner al bh i lo && lineCorner al bh (i+1) lo &&
  lineCorner ah bl i lo && lineCorner ah bl (i+1) lo &&
  lineCorner ah bh i lo && lineCorner ah bh (i+1) lo

/-- Bounds in units of 9/10. The upper index allows the entire bin up to
its open right endpoint. At zero arm length we use the full offset range. -/
def offsetOK (j i k hi lo : ℕ) : Bool :=
  let al := 63+3*j
  let ah := 66+3*j
  let bl := 63+3*k
  let bh := 66+3*k
  Nat.ble hi 100 && Nat.ble lo 100 &&
    (Nat.ble 100 hi || (Nat.ble 1 i && bisCorner ah bl i hi && bisCorner bh al i hi)) &&
    (Nat.ble lo 0 || (Nat.ble 1 i && lineCorners al ah bl bh i lo))

def intH (j : ℕ) : ℤ :=
  match j with
  | 0 | 1 | 2 => 0
  | 3 => -6223233
  | 4 => -7228889
  | 5 => -8585723
  | 6 => -8883699
  | 7 => -10014559
  | _ => -11020229

def intV (j : ℕ) : ℤ :=
  match j with
  | 0 => 18188794
  | 1 => 21218945
  | 2 => 22916184
  | 3 => 7035277
  | 4 => 6957364
  | 5 => 6708358
  | 6 => 5451948
  | 7 => 3446343
  | _ => 0

/-- Clear 10⁸ times the common denominator 32400 of the normalized squares
and the deficit ratio. Maximizing both summands checks all four corners. -/
def momentOK (j i d y budget : ℕ) : Bool :=
  let h := intH j
  let v := intV j
  let D : ℤ := d
  let I : ℤ := i
  let J : ℤ := j
  let cr := (D - 6) * (-6187828) + (3 - D) * h
  let ca := D * h
  decide (
    32400 * (D * (37542601 - 2 * 6187828 - h) + (y : ℤ) * D * (3 - D) + budget) +
      81 * v * (51 * D - 400 * (3 - D)) +
      4 * (max (cr * I ^ 2) (cr * (I + 1) ^ 2) +
        max (ca * (63 + 3 * J) ^ 2) (ca * (66 + 3 * J) ^ 2)) ≤
    32400 * 100000000 * (1 + D))

def upperCorner (u t b n d : ℕ) : Bool :=
  decide ((u+t)^2*d ≤ b^2*d + 2*u*t*n)

def lowerCorner (u t b n d : ℕ) : Bool :=
  decide (b^2*d + 2*u*t*n ≤ (u+t)^2*d)

def lowerEdge (u t0 t1 b n d : ℕ) : Bool :=
  lowerCorner u t0 b n d && lowerCorner u t1 b n d &&
    (decide (u*n < (u+t0)*d) || decide ((u+t1)*d < u*n) ||
      decide ((u*n)^2 + (b*d)^2 ≤ 2*(u*n)*(u*d)))

/-- The encoded value of a cosine x is (1+x)·10¹⁵. The two extreme bounds
follow from the geometric range, including in a bin touching zero length. -/
def cosOK (j i k lo hi : ℕ) : Bool :=
  let d := 10^15
  let a := 63+3*j
  let a' := 66+3*j
  let b := 63+3*k
  let b' := 66+3*k
  decide (hi ≤ 2*d) &&
    (decide (lo = 0) || (decide (0 < i) &&
      lowerEdge a i (i+1) b' lo d && lowerEdge i a a' b' lo d)) &&
    (decide (hi = 2*d) || (decide (0 < i) &&
      upperCorner a i b hi d && upperCorner a (i+1) b hi d &&
      upperCorner a' i b hi d && upperCorner a' (i+1) b hi d))

def chordCornerOK (i idx a b : ℕ) (same : Bool) : Bool :=
  let u := 10^15
  let q := 2*(i+1)^2
  let w := (idx+1)^2
  let pos := decide (q*u*(a+b) < q*a*b + w*u^2)
  let left := q^2*(a^2+b^2) + 2*q*w*a*b + w^2*u^2
  let right := 2*q^2*a*b + 2*q*w*u*(a+b)
  if same then pos || decide (left < right) else pos && decide (right < left)

/-- Certify that the base lies below the next bin cut, or is in range
of the final cumulative bound. -/
def chordOK (i k l a b c d idx : ℕ) (same : Bool) : Bool :=
  decide (idx = 179) || (decide (idx < 179) &&
    (decide (132 + 3*(k+l) < idx+1) || decide (2*(i+1) < idx+1) ||
      ((same || decide (2*10^15 < a+c) || decide (b+d < 2*10^15)) &&
        chordCornerOK i idx a c same && chordCornerOK i idx a d same &&
        chordCornerOK i idx b c same && chordCornerOK i idx b d same)))

def leafOK (w : Weights) (j i : Nat) (u : Row) (k : Nat) : Bool :=
  cosOK j i k (u.lo k) (u.hi k) &&
  offsetOK j i k (u.up k) (u.dn k) &&
  Nat.ble (w.w j k i + w.f j k i + w.y (u.up k)) (u.arm k + w.y (u.dn k))

def baseOK (w : Weights) (i : Nat) (u : Row) (k l : Nat) (same : Bool) : Bool :=
  chordOK i k l (u.lo k) (u.hi k) (u.lo l) (u.hi l) (u.idx k l same) same &&
  Nat.ble (u.base k l same) (w.w k l (u.idx k l same))

def rowOK (w : Weights) (j i : Nat) (u : Row) : Bool :=
  every (fun d => momentOK j i d (w.y 100) (u.budget d)) 4 &&
  perLeaf j i (leafOK w j i u) &&
  (perLeaf j i fun k => perLeaf j i fun l =>
    baseOK w i u k l false && baseOK w i u k l true) &&
  costOK j i u

def Valid (w : Weights) : Prop :=
  weightsOK w = true ∧ ∀ j < 9, ∀ i < 180, ∃ u, rowOK w j i u = true

inductive Bank where
  | single (n : Nat)
  | split (left right : Bank)

def Bank.get : Bank → Nat → Nat
  | .single n, _ => n
  | .split l r, i => bif Nat.beq (i%2) 0 then l.get (i/2) else r.get (i/2)

def fieldAt (width data i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight data (Nat.mul i width)) (Nat.pow 2 width)

def unpackWeights (w f : Bank) (y : Nat) : Weights where
  w j k := fieldAt 32 (w.get (j*9+k))
  f j k := fieldAt 32 (f.get (j*9+k))
  y := fieldAt 32 y

def unpackRow (lo hi up dn arm idx base budget : Nat) : Row where
  lo := fieldAt 52 lo
  hi := fieldAt 52 hi
  up := fieldAt 8 up
  dn := fieldAt 8 dn
  arm := fieldAt 32 arm
  idx k l same := fieldAt 8 idx (2*(9*k+l) + (bif same then 1 else 0))
  base k l same := fieldAt 32 base (2*(9*k+l) + (bif same then 1 else 0))
  budget := fieldAt 32 budget

def Covers (w : Weights) (j a b : Nat) : Prop :=
  ∀ i, a ≤ i → i < b → ∃ u, rowOK w j i u = true

end Esgk.ShellBalance


