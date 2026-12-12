-- Prove2me | Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
-- name    : RleRelaxationV3_8MRSX3
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T06:51:56.029269+00:00
-- url     : https://prove2.me/theorems/824ecb34-ed90-590d-b247-cdcc129c7765
-- title:
--   Core Lean 4 Definitions for Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationari
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Measurement Channels** (`ARR-2026-3RH54K4NC58MRSX3`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/RleRelaxationV3.lean` ([AIRR.SCIENCE record `ARR-2026-3RH54K4NC58MRSX3`](https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum Meas", AIRR.SCIENCE record ARR-2026-3RH54K4NC58MRSX3, https://airr.science/papers/ARR-2026-3RH54K4NC58MRSX3/ (DOI: 10.5281/zenodo.24659616) — src/lean/RleRelaxationV3.lean (definitions)

/-
  RleRelaxationV3.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization for
  ARR-2026-3RH54K4NC58MRSX3 v3:
    "Exact Relaxation Optima, Global Two-Parameter Torus Bounds, Simplex Reweighting
     to 25/34, and Rational Clarke Stationarity on U(6)^3 for Four-Basis Quantum
     Measurement Channels"

  Zero external dependencies (no Mathlib), `-DwarningAsError=true`,
  0 `sorry`, 0 `native_decide`, 0 custom axioms.
-/

namespace RleRelaxationV3

/-- Exact rational numbers with strictly positive denominator. -/
structure Q where
  num : Int
  den : Nat
  hden : den > 0

def qZero : Q := ⟨0, 1, by decide⟩
def qOne  : Q := ⟨1, 1, by decide⟩
def qTwo  : Q := ⟨2, 1, by decide⟩
def qOfInt (n : Int) : Q := ⟨n, 1, by decide⟩
def qOfNat (n : Nat) : Q := ⟨(n : Int), 1, by decide⟩

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.hden⟩
def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def qSq (a : Q) : Q := qMul a a

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qNonneg (a : Q) : Prop := (0 : Int) ≤ a.num
def qPos (a : Q) : Prop := (0 : Int) < a.num

instance (a b : Q) : Decidable (qEq a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : Q) : Decidable (qLe a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : Q) : Decidable (qLt a b) := inferInstanceAs (Decidable (_ < _))
instance (a : Q) : Decidable (qNonneg a) := inferInstanceAs (Decidable (_ ≤ _))
instance (a : Q) : Decidable (qPos a) := inferInstanceAs (Decidable (_ < _))

def qMax (a b : Q) : Q := if qLe a b then b else a

/-! ## Section 1: Exact Two-Parameter RLE Overlap Polynomials on T^2 -/

/-- Exact 2-parameter RLE overlap entries `(A, B, C1, C0)` in terms of
    `u = sin^2(theta_x)` and `v = sin(theta_x) * cos(theta_t + pi/3)`. -/
def rleA (u v : Q) : Q :=
  qMul ⟨4, 9, by decide⟩ (qMul (qSub qOne u) (qAdd (qAdd qOne u) (qMul qTwo v)))

def rleB (u v : Q) : Q :=
  qMul ⟨1, 9, by decide⟩ (qSq (qSub (qSub (qMul qTwo u) (qMul qTwo v)) qOne))

def rleC1 (u v : Q) : Q :=
  qMul ⟨1, 9, by decide⟩ (qMul (qSub qOne u) (qAdd (qSub (qMul (qOfInt 4) u) (qMul (qOfInt 4) v)) qOne))

def rleC0 (u v : Q) : Q :=
  qMul ⟨1, 9, by decide⟩
    (qAdd (qSub (qSub (qSub (qAdd (qMul (qOfInt 4) (qSq u)) (qMul (qOfInt 4) (qMul u v)))
                             (qMul qTwo (qSq v))) u) (qMul qTwo v)) qOne)

/-- Sector polynomials on the full 2-parameter RLE torus (compact canonical-denominator form):
    `s0(u) = (1 + 4u - 8u^2)/3` on `1_3 x e_-`,
    `s2d(v) = (1 + 2v - 2v^2)/3` on `1_3^perp x e_-`,
    `k2d(u, v) = (1 - 2u + 6v - 8uv + 2v^2)/3` on `1_3^perp x e_+`. -/
def s0Poly (u : Q) : Q :=
  ⟨(u.den : Int) * (u.den : Int) + 4 * u.num * (u.den : Int) - 8 * (u.num * u.num),
   3 * (u.den * u.den), Nat.mul_pos (by decide) (Nat.mul_pos u.hden u.hden)⟩

def s2dPoly (v : Q) : Q :=
  ⟨(v.den : Int) * (v.den : Int) + 2 * v.num * (v.den : Int) - 2 * (v.num * v.num),
   3 * (v.den * v.den), Nat.mul_pos (by decide) (Nat.mul_pos v.hden v.hden)⟩

def k2dPoly (u v : Q) : Q :=
  ⟨((u.den : Int) - 2 * u.num) * ((v.den : Int) * (v.den : Int)) +
   (6 * (u.den : Int) - 8 * u.num) * (v.num * (v.den : Int)) +
   2 * (u.den : Int) * (v.num * v.num),
   3 * (u.den * (v.den * v.den)),
   Nat.mul_pos (by decide) (Nat.mul_pos u.hden (Nat.mul_pos v.hden v.hden))⟩

/-- 1D RLE slice `k(u) = 8 u^2 - 10 u + 3`. -/
def k1dPoly (u : Q) : Q :=
  ⟨8 * (u.num * u.num) - 10 * u.num * (u.den : Int) + 3 * ((u.den : Int) * (u.den : Int)),
   u.den * u.den, Nat.mul_pos u.hden u.hden⟩

/-- Exact mean squared chordal distance polynomial on the 1D RLE slice. -/
def distPoly (u : Q) : Q :=
  let u2 := qSq u
  let u3 := qMul u2 u
  let u4 := qSq u2
  qMul ⟨-1, 30, by decide⟩
    (qAdd (qSub (qAdd (qSub (qMul (qOfInt 448) u4) (qMul (qOfInt 1024) u3))
                      (qMul (qOfInt 888) u2))
                (qMul (qOfInt 352) u))
          (qOfInt 25))

/-! ## Section 2: Global Two-Parameter Torus Optimum (`73/100`) & Uniqueness -/

/-- The 5-curve Cauchy-interlacing lower bound `H_2D(u, v)` on `lambda_max(G_123) - 1`. -/
def h2dBound (u v : Q) : Q :=
  qMax (s0Poly u)
    (qMax (qMul (qOfInt (-2)) (s0Poly u))
      (qMax (s2dPoly v)
        (qMax (qMul (qOfInt (-2)) (s2dPoly v)) (qNeg (k2dPoly u v)))))

/-! ## Section 3: Non-Uniform Simplex Reweighting (`25/34`), Universal Ceiling (`3/4`),
    Distance Reversal, Product Ceiling (`2/3`), and Exact Clarke Dual Certificates -/

/-- Compressed Rayleigh numerator `R(p1,p2,p3) = (p1^2+p2^2+p3^2) + (2/25)(p1 p2 + p2 p3 + p3 p1)`. -/
def simplexRayleighNum (p1 p2 p3 : Q) : Q :=
  ⟨25 * (p1.num * p1.num * ((p2.den : Int) * (p2.den : Int)) * ((p3.den : Int) * (p3.den : Int)) +
         p2.num * p2.num * ((p1.den : Int) * (p1.den : Int)) * ((p3.den : Int) * (p3.den : Int)) +
         p3.num * p3.num * ((p1.den : Int) * (p1.den : Int)) * ((p2.den : Int) * (p2.den : Int))) +
    2 * (p1.num * p2.num * (p1.den : Int) * (p2.den : Int) * ((p3.den : Int) * (p3.den : Int)) +
         p2.num * p3.num * (p2.den : Int) * (p3.den : Int) * ((p1.den : Int) * (p1.den : Int)) +
         p3.num * p1.num * (p3.den : Int) * (p1.den : Int) * ((p2.den : Int) * (p2.den : Int))),
   25 * (p1.den * p1.den * (p2.den * p2.den) * (p3.den * p3.den)),
   Nat.mul_pos (by decide)
     (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1.hden p1.hden) (Nat.mul_pos p2.hden p2.hden))
       (Nat.mul_pos p3.hden p3.hden))⟩

end RleRelaxationV3


