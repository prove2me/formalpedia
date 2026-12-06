-- Prove2me | Definitions.hex_35.hex_b4.Def_SscArrayInterpolation
-- name    : SscArrayInterpolation
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:11.060624+00:00
-- url     : https://prove2.me/theorems/35b45ef1-d63a-5e05-9236-28613683f447
-- title:
--   Divided-difference interpolation on dense arrays
-- statement:
--   Eliminate samples by Newton divided differences and reconstruct all coefficients in the truncated polynomial extension using the certified search for unit inverses.

import Definitions.hex_5b.hex_6e.Def_SscRingInverse

namespace Ssc.D1.RingCode

/-- Add two ascending lists of polynomial coefficients, supplying zero at missing positions. -/
def addCoefficients {B : Type} (ops : RingCode B) : List B → List B → List B
  | [], ys => ys
  | x::xs, [] => x::xs
  | x::xs, y::ys => ops.add x y :: addCoefficients ops xs ys

/-- The coefficients of a + (Z - t)Q. -/
def newtonStep {B : Type} (ops : RingCode B) (a t : B) (q : List B) : List B :=
  addCoefficients ops (a::q) (q.map (fun c => ops.sub ops.zero (ops.mul t c)))

/-- Eliminate the first point. The difference inverse is computed in the coefficient
extension and embedded into the value ring, where the outer variable may be nilpotent. -/
def dividedValue {A B : Type} (ops : RingCode B) (invDiff : A → A → B)
    (head row : A × B) : A × B :=
  (row.1,ops.mul (ops.sub row.2 head.2) (invDiff row.1 head.1))

def interpolateRows {A B : Type} (ops : RingCode B) (embed : A → B) (invDiff : A → A → B) :
    ℕ → List (A × B) → List B
  | 0, _ => []
  | _+1, [] => []
  | n+1, q::qs =>
    let rest := interpolateRows ops embed invDiff n (qs.map (dividedValue ops invDiff q))
    newtonStep ops q.2 (embed q.1) rest

/-- The output list consists of polynomial coefficients in ascending order. -/
def interpolate {A B : Type} (ops : RingCode B) (embed : A → B) (invDiff : A → A → B)
    (rows : List (A × B)) : List B := interpolateRows ops embed invDiff rows.length rows

noncomputable def readPolynomial {B R : Type} [CommRing R] (read : B → R) : List B → Polynomial R
  | [] => 0
  | x::xs => Polynomial.C (read x)+Polynomial.X*readPolynomial read xs

/-- Embed a coefficient into the truncated power series ring as its constant term. -/
def constantRow {B : Type} (ops : RingCode B) (width : ℕ) (b : B) : Vector B (width+1) :=
  Vector.ofFn (fun i => if i=0 then b else ops.zero)

/-- Interpolation at all binary power-basis words with values in the full two-variable
coefficient tower. The inverse search concerns the inner extension only. -/
def towerInterpolant {p d t : ℕ} (low : Vector (ZMod (2^p)) (d+1))
    (values : (Fin (d+1) → Bool) → Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) :
    List (Vector (Vector (ZMod (2^p)) (d+1)) (t+1)) :=
  let base := (residues p).quotient low
  let embed := constantRow base t
  let invDiff := fun x y => embed ((inverse low (base.sub x y)).getD base.zero)
  interpolate (tower (t:=t) p low) embed invDiff ((bitWords (d+1)).map (fun w => (bitVector w,values w)))

end Ssc.D1.RingCode


