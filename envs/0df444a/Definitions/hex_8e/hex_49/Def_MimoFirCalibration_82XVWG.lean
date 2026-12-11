-- Prove2me | Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
-- name    : MimoFirCalibration_82XVWG
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T20:53:57.852983+00:00
-- url     : https://prove2.me/theorems/8e496a07-1888-52c6-b266-220e98edf7be
-- title:
--   Core Lean 4 Definitions for Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters** (`ARR-2026-26MRFNJPNM82XVWG`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/MimoFirCalibration.lean` ([AIRR.SCIENCE record `ARR-2026-26MRFNJPNM82XVWG`](https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters", AIRR.SCIENCE record ARR-2026-26MRFNJPNM82XVWG, https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/ — lean/MimoFirCalibration.lean (definitions)

/-
  MimoFirCalibration.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
    ARR-2026-26MRFNJPNM82XVWG (v2)
    "Irreducible Channel Mixing and Exponential Calibration Laws for
     Matrix-Polynomial and Linear-Phase MIMO FIR Filters"
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)

  Zero external dependencies, zero Mathlib, zero sorry, zero native_decide,
  zero custom axioms. Audited by AuditAxioms.lean under `lean -DwarningAsError=true`.
-/

namespace MimoFirCalibration

/-! ## 1. Exact Rational Arithmetic `Q` -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

def qOfInt (n : Int) : Q := ⟨n, 1, Nat.zero_lt_one⟩
def qZero : Q := qOfInt 0
def qOne : Q := qOfInt 1

def qMk (n : Int) (d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def qNeg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩

def qAdd (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qSub (a b : Q) : Q := qAdd a (qNeg b)

def qMul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qPow (a : Q) : Nat → Q
  | 0 => qOne
  | n + 1 => qMul a (qPow a n)

def qEq (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def qEqb (a b : Q) : Bool := a.num * (b.den : Int) == b.num * (a.den : Int)
def qLeb (a b : Q) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))
def qLtb (a b : Q) : Bool := decide (a.num * (b.den : Int) < b.num * (a.den : Int))

/-! ## 2. Exact Polynomial Ring `QPoly` and Root-Count Obstruction (Lemma 2.2) -/

abbrev QPoly := List Q

/-- Horner evaluation: `[c0, c1, c2]` evaluates to `c0 + x * (c1 + x * c2)`. -/
def evalQPoly : QPoly → Q → Q
  | [], _ => qZero
  | c :: cs, x => qAdd c (qMul x (evalQPoly cs x))

def qPolyAdd : QPoly → QPoly → QPoly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => qAdd a b :: qPolyAdd p q

def qPolyScale (s : Q) : QPoly → QPoly
  | [] => []
  | a :: p => qMul s a :: qPolyScale s p

def qPolySub (p q : QPoly) : QPoly := qPolyAdd p (qPolyScale (qOfInt (-1)) q)

def qPolyMul : QPoly → QPoly → QPoly
  | [], _ => []
  | a :: p, q => qPolyAdd (qPolyScale a q) (qZero :: qPolyMul p q)

def qPolyPow (p : QPoly) : Nat → QPoly
  | 0 => [qOne]
  | n + 1 => qPolyMul p (qPolyPow p n)

def qPolyCoeffAt : QPoly → Nat → Q
  | [], _ => qZero
  | c :: _, 0 => c
  | _ :: cs, n + 1 => qPolyCoeffAt cs n

def qPolyEq (p q : QPoly) : Prop :=
  ∀ k : Nat, qEq (qPolyCoeffAt p k) (qPolyCoeffAt q k)

def qPolyEqbAux (p q : QPoly) : Nat → Bool
  | 0 => true
  | k + 1 => qEqb (qPolyCoeffAt p k) (qPolyCoeffAt q k) && qPolyEqbAux p q k

def qPolyEqb (p q : QPoly) : Bool :=
  qPolyEqbAux p q (Nat.max p.length q.length)

/-- Synthetic division of `p` by `(x - r)`: produces `(quot, rem)` with
    `evalQPoly p x = rem + (x - r) * evalQPoly quot x`. -/
def polyDivLinear (r : Q) : QPoly → QPoly × Q
  | [] => ([], qZero)
  | [c] => ([], c)
  | c :: cs =>
      let (qTail, remTail) := polyDivLinear r cs
      (remTail :: qTail, qAdd c (qMul r remTail))

def PairwiseDistinctQ : List Q → Prop
  | [] => True
  | r :: rs => (∀ s ∈ rs, ¬ qEq s r) ∧ PairwiseDistinctQ rs

/-! ## 3. Structural Bernstein Positivity Theorem (Arbitrary Degree on [0, 1]) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def bernsteinBasisPoly (m k : Nat) : QPoly :=
  qPolyScale (qOfInt (chooseNat m k : Int))
    (qPolyMul (qPolyPow [qZero, qOne] k) (qPolyPow [qOne, qOfInt (-1)] (m - k)))

def bernsteinPolyAux (m : Nat) : Nat → List Q → QPoly
  | _, [] => []
  | k, b :: bs => qPolyAdd (qPolyScale b (bernsteinBasisPoly m k)) (bernsteinPolyAux m (k + 1) bs)

def bernsteinPoly (bs : List Q) : QPoly :=
  bernsteinPolyAux (bs.length - 1) 0 bs

def bernsteinBasisEval (m k : Nat) (t : Q) : Q :=
  qMul (qOfInt (chooseNat m k : Int)) (qMul (qPow t k) (qPow (qSub qOne t) (m - k)))

def bernsteinEvalAux (m : Nat) : Nat → List Q → Q → Q
  | _, [], _ => qZero
  | k, b :: bs, t => qAdd (qMul b (bernsteinBasisEval m k t)) (bernsteinEvalAux m (k + 1) bs t)

def bernsteinEval (bs : List Q) (t : Q) : Q :=
  bernsteinEvalAux (bs.length - 1) 0 bs t

/-- Partition of unity for Bernstein basis: `∑_{k=0}^m C(m,k) t^k (1-t)^(m-k) = (t + (1-t))^m = 1`.
    Proved cleanly via `qPoly` equality for any fixed list of all-`1` coefficients! -/
def bernsteinSum (m : Nat) (t : Q) : Q :=
  bernsteinEvalAux m 0 (List.replicate (m + 1) qOne) t

/-! ## 4. Exact 2x2 and 3x3 Matrix Polynomial Utilities over Q -/

abbrev Mat2 := (Q × Q) × (Q × Q)
abbrev Vec2 := Q × Q
abbrev Mat2Poly := (QPoly × QPoly) × (QPoly × QPoly)

def mat2Sym (A : Mat2) : Prop := qEq A.1.2 A.2.1

def mat2Add (A B : Mat2) : Mat2 :=
  ((qAdd A.1.1 B.1.1, qAdd A.1.2 B.1.2), (qAdd A.2.1 B.2.1, qAdd A.2.2 B.2.2))

def mat2Scale (s : Q) (A : Mat2) : Mat2 :=
  ((qMul s A.1.1, qMul s A.1.2), (qMul s A.2.1, qMul s A.2.2))

def mat2Mul (A B : Mat2) : Mat2 :=
  ((qAdd (qMul A.1.1 B.1.1) (qMul A.1.2 B.2.1),
    qAdd (qMul A.1.1 B.1.2) (qMul A.1.2 B.2.2)),
   (qAdd (qMul A.2.1 B.1.1) (qMul A.2.2 B.2.1),
    qAdd (qMul A.2.1 B.1.2) (qMul A.2.2 B.2.2)))

def mat2MulVec (A : Mat2) (v : Vec2) : Vec2 :=
  (qAdd (qMul A.1.1 v.1) (qMul A.1.2 v.2),
   qAdd (qMul A.2.1 v.1) (qMul A.2.2 v.2))

def mat2EvalQuad (C0 C1 C2 : Mat2) (x : Q) : Mat2 :=
  mat2Add C0 (mat2Add (mat2Scale x C1) (mat2Scale (qMul x x) C2))

def vec2Eq (u v : Vec2) : Prop := qEq u.1 v.1 ∧ qEq u.2 v.2

def mat2DetPoly (M : Mat2Poly) : QPoly :=
  qPolySub (qPolyMul M.1.1 M.2.2) (qPolyMul M.1.2 M.2.1)

def mat2QuadPoly (C0 C1 C2 : Mat2) : Mat2Poly :=
  (([C0.1.1, C1.1.1, C2.1.1], [C0.1.2, C1.1.2, C2.1.2]),
   ([C0.2.1, C1.2.1, C2.2.1], [C0.2.2, C1.2.2, C2.2.2]))

def qPolyComposeLinear (a b : Q) : QPoly → QPoly
  | [] => []
  | c :: cs => qPolyAdd [c] (qPolyMul [a, b] (qPolyComposeLinear a b cs))

def mat2ComposeLinear (a b : Q) (M : Mat2Poly) : Mat2Poly :=
  ((qPolyComposeLinear a b M.1.1, qPolyComposeLinear a b M.1.2),
   (qPolyComposeLinear a b M.2.1, qPolyComposeLinear a b M.2.2))

def mat2PolyScaleAdd (rho sgn : Q) (M : Mat2Poly) : Mat2Poly :=
  ((qPolyAdd [rho] (qPolyScale sgn M.1.1), qPolyScale sgn M.1.2),
   (qPolyScale sgn M.2.1, qPolyAdd [rho] (qPolyScale sgn M.2.2)))

abbrev Vec3 := Q × Q × Q
abbrev Mat3 := (Q × Q × Q) × (Q × Q × Q) × (Q × Q × Q)
abbrev Mat3Poly := (QPoly × QPoly × QPoly) × (QPoly × QPoly × QPoly) × (QPoly × QPoly × QPoly)

def mat3Sym (A : Mat3) : Prop :=
  qEq A.1.2.1 A.2.1.1 ∧ qEq A.1.2.2 A.2.2.1 ∧ qEq A.2.1.2.2 A.2.2.2.1

def mat3Add (A B : Mat3) : Mat3 :=
  ((qAdd A.1.1 B.1.1, qAdd A.1.2.1 B.1.2.1, qAdd A.1.2.2 B.1.2.2),
   (qAdd A.2.1.1 B.2.1.1, qAdd A.2.1.2.1 B.2.1.2.1, qAdd A.2.1.2.2 B.2.1.2.2),
   (qAdd A.2.2.1 B.2.2.1, qAdd A.2.2.2.1 B.2.2.2.1, qAdd A.2.2.2.2 B.2.2.2.2))

def mat3Scale (s : Q) (A : Mat3) : Mat3 :=
  ((qMul s A.1.1, qMul s A.1.2.1, qMul s A.1.2.2),
   (qMul s A.2.1.1, qMul s A.2.1.2.1, qMul s A.2.1.2.2),
   (qMul s A.2.2.1, qMul s A.2.2.2.1, qMul s A.2.2.2.2))

def dot3 (a b : Vec3) : Q :=
  qAdd (qMul a.1 b.1) (qAdd (qMul a.2.1 b.2.1) (qMul a.2.2 b.2.2))

def mat3MulVec (A : Mat3) (v : Vec3) : Vec3 :=
  (dot3 A.1 v, dot3 A.2.1 v, dot3 A.2.2 v)

def mat3EvalQuad (C0 C1 C2 : Mat3) (x : Q) : Mat3 :=
  mat3Add C0 (mat3Add (mat3Scale x C1) (mat3Scale (qMul x x) C2))

def vec3Eq (u v : Vec3) : Prop := qEq u.1 v.1 ∧ qEq u.2.1 v.2.1 ∧ qEq u.2.2 v.2.2

def mat3QuadPoly (C0 C1 C2 : Mat3) : Mat3Poly :=
  (([C0.1.1, C1.1.1, C2.1.1], [C0.1.2.1, C1.1.2.1, C2.1.2.1], [C0.1.2.2, C1.1.2.2, C2.1.2.2]),
   ([C0.2.1.1, C1.2.1.1, C2.2.1.1], [C0.2.1.2.1, C1.2.1.2.1, C2.2.1.2.1], [C0.2.1.2.2, C1.2.1.2.2, C2.2.1.2.2]),
   ([C0.2.2.1, C1.2.2.1, C2.2.2.1], [C0.2.2.2.1, C1.2.2.2.1, C2.2.2.2.1], [C0.2.2.2.2, C1.2.2.2.2, C2.2.2.2.2]))

def mat3ComposeLinear (a b : Q) (M : Mat3Poly) : Mat3Poly :=
  ((qPolyComposeLinear a b M.1.1, qPolyComposeLinear a b M.1.2.1, qPolyComposeLinear a b M.1.2.2),
   (qPolyComposeLinear a b M.2.1.1, qPolyComposeLinear a b M.2.1.2.1, qPolyComposeLinear a b M.2.1.2.2),
   (qPolyComposeLinear a b M.2.2.1, qPolyComposeLinear a b M.2.2.2.1, qPolyComposeLinear a b M.2.2.2.2))

def mat3PolyScaleAdd (rho sgn : Q) (M : Mat3Poly) : Mat3Poly :=
  ((qPolyAdd [rho] (qPolyScale sgn M.1.1), qPolyScale sgn M.1.2.1, qPolyScale sgn M.1.2.2),
   (qPolyScale sgn M.2.1.1, qPolyAdd [rho] (qPolyScale sgn M.2.1.2.1), qPolyScale sgn M.2.1.2.2),
   (qPolyScale sgn M.2.2.1, qPolyScale sgn M.2.2.2.1, qPolyAdd [rho] (qPolyScale sgn M.2.2.2.2)))

def mat3Minor1Poly (M : Mat3Poly) : QPoly := M.1.1

def mat3Minor2Poly (M : Mat3Poly) : QPoly :=
  qPolySub (qPolyMul M.1.1 M.2.1.2.1) (qPolyMul M.1.2.1 M.2.1.1)

def mat3DetPoly (M : Mat3Poly) : QPoly :=
  let m00 := qPolySub (qPolyMul M.2.1.2.1 M.2.2.2.2) (qPolyMul M.2.1.2.2 M.2.2.2.1)
  let m01 := qPolySub (qPolyMul M.2.1.1 M.2.2.2.2) (qPolyMul M.2.1.2.2 M.2.2.1)
  let m02 := qPolySub (qPolyMul M.2.1.1 M.2.2.2.1) (qPolyMul M.2.1.2.1 M.2.2.1)
  qPolyAdd (qPolySub (qPolyMul M.1.1 m00) (qPolyMul M.1.2.1 m01)) (qPolyMul M.1.2.2 m02)

/-! ## 5. Exact `d = 2` Quadratic Witness & 5-Tap Palindromic MIMO FIR (Sections 5.1 & 5.2) -/

def C0_d2 : Mat2 := ((qMk 61 96, qMk 7 48), (qMk 7 48, qMk 61 96))
def C1_d2 : Mat2 := ((qMk 7 24, qMk 7 48), (qMk 7 48, qMk 77 96))
def C2_d2 : Mat2 := ((qMk (-7) 24, qMk (-7) 24), (qMk (-7) 24, qMk (-7) 16))

def B0_d2 : Mat2 := ((qMk (-189) 512, qMk (-189) 512), (qMk (-189) 512, qMk (-567) 1024))
def B1_d2 : Mat2 := ((qMk (-63) 128, qMk (-21) 32), (qMk (-21) 32, qMk (-21) 64))
def B2_d2 : Mat2 := ((qMk (-149) 768, qMk (-665) 768), (qMk (-665) 768, qMk (-235) 1536))

def P_d2_shifted : Mat2Poly :=
  mat2ComposeLinear (qOfInt (-1)) qOne (mat2QuadPoly C0_d2 C1_d2 C2_d2)

def d2_minus_m1_bern : List Q := [qMk 35 48, qMk 7 24, qMk 7 48]
def d2_minus_det_bern : List Q := [qMk 1421 1536, qMk 2597 6144, qMk 4655 27648, qMk 931 18432, qZero]
def d2_plus_m1_bern : List Q := [qMk 5 6, qMk 61 48, qMk 17 12]
def d2_plus_det_bern : List Q := [qMk 1 16, qMk 1711 3072, qMk 3835 3456, qMk 3707 2304, qMk 1525 768]

/-! ## 6. Exact `d = 3` Quadratic Witness, Noncommuting Reducible Separator & 5-Tap MIMO FIR (Section 5.3) -/

def C0_d3 : Mat3 :=
  ((qMk 71 96, qZero, qMk 3 32),
   (qZero, qMk 11 24, qMk (-1) 8),
   (qMk 3 32, qMk (-1) 8, qMk 25 32))

def C1_d3 : Mat3 :=
  ((qMk 2 3, qZero, qMk (-1) 4),
   (qZero, qMk 19 24, qMk 5 24),
   (qMk (-1) 4, qMk 5 24, qMk 1 3))

def C2_d3 : Mat3 :=
  ((qMk (-7) 24, qZero, qMk 1 8),
   (qZero, qMk (-1) 4, qMk (-1) 12),
   (qMk 1 8, qMk (-1) 12, qMk (-1) 8))

def B0_d3 : Mat3 :=
  ((qMk (-189) 512, qZero, qMk 81 512),
   (qZero, qMk (-81) 256, qMk (-27) 256),
   (qMk 81 512, qMk (-27) 256, qMk (-81) 512))

def B1_d3 : Mat3 :=
  ((qMk (-9) 128, qZero, qMk 9 128),
   (qZero, qMk 3 16, qZero),
   (qMk 9 128, qZero, qMk 3 128))

def B2_d3 : Mat3 :=
  ((qMk 97 256, qZero, qMk 75 256),
   (qZero, qMk 163 384, qMk (-79) 384),
   (qMk 75 256, qMk (-79) 384, qMk 527 768))

def det3Int (a b c : Int × Int × Int) : Int :=
  a.1 * (b.2.1 * c.2.2 - b.2.2 * c.2.1) -
  b.1 * (a.2.1 * c.2.2 - a.2.2 * c.2.1) +
  c.1 * (a.2.1 * b.2.2 - a.2.2 * b.2.1)

def P_d3_shifted : Mat3Poly :=
  mat3ComposeLinear (qOfInt (-1)) qOne (mat3QuadPoly C0_d3 C1_d3 C2_d3)

def d3_minus_m1_bern : List Q := [qMk 179 160, qMk 79 160, qMk 77 480]
def d3_minus_m2_bern : List Q :=
  [qMk 15931 9600, qMk 64103 76800, qMk 137441 345600, qMk 4511 25600, qMk 4081 57600]
def d3_minus_m3_bern : List Q :=
  [qMk 168001 384000, qMk 997487 4608000, qMk 70271 691200, qMk 22909 512000,
   qMk 37567 2073600, qMk 272203 41472000, qMk 2333 1152000]

def d3_plus_m1_bern : List Q := [qMk 109 160, qMk 209 160, qMk 787 480]
def d3_plus_m2_bern : List Q :=
  [qMk 2071 9600, qMk 41063 76800, qMk 372881 345600, qMk 42911 25600, qMk 128281 57600]
def d3_plus_m3_bern : List Q :=
  [qMk 29171 384000, qMk 1537777 4608000, qMk 2784353 3456000, qMk 736227 512000,
   qMk 22500049 10368000, qMk 122077973 41472000, qMk 4270183 1152000]

def firEntryPoly (b0 b1 b2 : Q) : QPoly :=
  qPolyAdd [b2] (qPolyAdd (qPolyScale (qOfInt 2) [qZero, b1])
    (qPolyScale (qOfInt 2) (qPolyScale b0 [qOfInt (-1), qZero, qOfInt 2])))

/-! ## 7. Affine Precursor & Theorem 2.1 Sharpened Envelope Inequalities -/

end MimoFirCalibration


