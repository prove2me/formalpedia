-- Prove2me | Definitions.hex_59.hex_51.Def_NonlinearChoiWeyl_8F3AVS
-- name    : NonlinearChoiWeyl_8F3AVS
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T12:30:24.580343+00:00
-- url     : https://prove2.me/theorems/59514550-3fc4-592c-ab23-a0e29dc72156
-- title:
--   Core Lean 4 Definitions for Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold** (`ARR-2026-5B0SSE6BHG8F3AVS`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/NonlinearChoiWeyl.lean` ([AIRR.SCIENCE record `ARR-2026-5B0SSE6BHG8F3AVS`](https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs, and Exponential Growth of the k-Positivity Threshold", AIRR.SCIENCE record ARR-2026-5B0SSE6BHG8F3AVS, https://airr.science/papers/ARR-2026-5B0SSE6BHG8F3AVS/ — src/lean/NonlinearChoiWeyl.lean (definitions)

/-!
# Nonlinear Choi-Jamiolkowski Duality, Projective Unitary d-Designs,
# and Exponential Growth of the k-Positivity Threshold

Standalone Lean 4.36.0 kernel verification (zero Mathlib dependencies, zero sorry,
zero floats, core axioms `[propext, Classical.choice, Quot.sound]` only).

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
License: MIT
-/

namespace Airr_8F3AVS

namespace NonlinearChoiWeyl

/-! ## Section 1: Exact Binomial Coefficients and Exponential Growth (Theorem 4.1) -/

/-- Exact binomial coefficient `choose n k`. -/
def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-! ## Section 2: Exact Pieri Identities and Adjoint-Determinant Thresholds (Theorem 3.2) -/

/-! ## Section 3: Exact Algebraic Riemann Curvature Operator-Norm Bound (Theorem 5.1) -/

/-! ## Section 4: Exact Projective Unitary d-Designs in PSU(2) (Theorem 2.3) -/

/-- Exact Gaussian integers `Z[i]`. -/
structure GInt where
  re : Int
  im : Int
deriving DecidableEq

namespace GInt
def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im
def scale (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩
end GInt

/-- Scaled quaternion `(a, b, c, d)` representing `((a+ib, c+id), (-c+id, a-ib)) / 2` in `SU(2)`. -/
structure Q4 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq

def Q4.normSq (q : Q4) : Int := q.a * q.a + q.b * q.b + q.c * q.c + q.d * q.d

/-- Canonical 12-element chiral tetrahedral group `A4 = 2T / {+-1}` scaled by 2 in `Z^4`. -/
def A4_list : List Q4 :=
  [ ⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩,
    ⟨1, 1, 1, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 1, -1, 1⟩, ⟨1, 1, -1, -1⟩,
    ⟨1, -1, 1, 1⟩, ⟨1, -1, 1, -1⟩, ⟨1, -1, -1, 1⟩, ⟨1, -1, -1, -1⟩ ]

/-- Entry `(r, c)` of the scaled `Sym^2(U)` representation (3x3, scaled by 4 in `Z[i]`,
    using unnormalized symmetric basis `{x^2, sqrt(2)*xy, y^2}` with exact `sqrt(2)` weights
    handled by tracking the squared parity `w(r) = 2` if `r = 1` else `1`).
    Specifically, `M(r, c)` equals `4 * sqrt(w(c) / w(r)) * rho_{(2)}(U)_{r,c}` in `Z[i]`! -/
def sym2Raw (q : Q4) (r c : Fin 3) : GInt :=
  let u00 : GInt := ⟨q.a, q.b⟩
  let u01 : GInt := ⟨q.c, q.d⟩
  let u10 : GInt := ⟨-q.c, q.d⟩
  let u11 : GInt := ⟨q.a, -q.b⟩
  match r.val, c.val with
  | 0, 0 => GInt.mul u00 u00
  | 0, 1 => GInt.scale 2 (GInt.mul u00 u01)
  | 0, 2 => GInt.mul u01 u01
  | 1, 0 => GInt.mul u00 u10
  | 1, 1 => GInt.add (GInt.mul u00 u11) (GInt.mul u01 u10)
  | 1, 2 => GInt.mul u01 u11
  | 2, 0 => GInt.mul u10 u10
  | 2, 1 => GInt.scale 2 (GInt.mul u10 u11)
  | _, _ => GInt.mul u11 u11

def sym2Weight (i : Fin 3) : Int := if i.val = 1 then 2 else 1

/-- Check exact Peter-Weyl 2-design orthogonality of `A4` across all `3^4 = 81`
    `(Sym^2, Sym^2)` matrix-coefficient pairs and all `9` `(Sym^2, det)` cross pairs:
    `sum_{g in A4} sym2Raw(g, r1, c1) * conj(sym2Raw(g, r2, c2))`
    must equal `12 * 16 * (1/3) * (w(c1)/w(r1)) * delta = 64 * (w(c1)/w(r1)) * delta`.
    Clearing `w(r1)`: `w(r1) * sum = 64 * w(c1)` iff `r1=r2 ∧ c1=c2`, else `0`! -/
def checkA4Sym2Sym2 : Bool :=
  (List.finRange 3).all fun r1 =>
  (List.finRange 3).all fun c1 =>
  (List.finRange 3).all fun r2 =>
  (List.finRange 3).all fun c2 =>
    let s := A4_list.foldl (fun acc q =>
      GInt.add acc (GInt.mul (sym2Raw q r1 c1) (GInt.conj (sym2Raw q r2 c2)))) GInt.zero
    let lhs := GInt.scale (sym2Weight r1) s
    let rhs : GInt := if r1 = r2 && c1 = c2 then ⟨64 * sym2Weight c1, 0⟩ else GInt.zero
    decide (lhs = rhs)

def checkA4Sym2Det : Bool :=
  (List.finRange 3).all fun r1 =>
  (List.finRange 3).all fun c1 =>
    let s := A4_list.foldl (fun acc q => GInt.add acc (sym2Raw q r1 c1)) GInt.zero
    decide (s = GInt.zero)

/-- Scaled trace of `Sym^2(U)` on `q in A4`: `s_{(2)}(U) = Tr(U)^2 - det(U) = a^2 - 1`.
    Wait: `Tr(U) = 2*(a/2) = a` since `q` is scaled by 2, so `s_{(2)}(U) = a^2 - 1`! -/
def a4_s2 (q : Q4) : Int := q.a * q.a - 1

/-- Exact `SO(3)` spin-`j` character `chi_j(U)` from `t = 2 cos(theta) = Tr(U)` via
    Chebyshev recurrence: `chi_0 = 1`, `chi_1 = t^2 - 1`, `chi_{j+1} = (t^2 - 2) chi_j - chi_{j-1}`
    (since `chi_j = U_{2j}(cos(theta/2))` satisfies `chi_j + chi_{j-1}`... wait:
    `2 cos(theta) = t^2 - 2` where `t = 2 cos(theta/2) = Tr(U)`!
    Let `c = 2 cos(theta) = t^2 - 2`. Then `chi_0 = 1`, `chi_1 = c + 1`,
    and `chi_{j+1} = c * chi_j - chi_{j-1} + 1`? Check:
    `chi_j(theta) = 1 + 2 cos(theta) + ... + 2 cos(j theta)`!
    Indeed: `chi_0 = 1`, `chi_1 = 1 + c`, `chi_2 = 1 + c + (c^2 - 2) = c^2 + c - 1 = c*(1+c) - 1`!
    Wait: `c * chi_j - chi_{j-1}` for `j=1`: `c(1+c) - 1 = c^2 + c - 1 = chi_2`!
    Check `j=2`: `c(c^2 + c - 1) - (c + 1) = c^3 + c^2 - 2c - 1`.
    And `chi_3 = chi_2 + 2 cos(3 theta) = (c^2 + c - 1) + (c^3 - 3c) = c^3 + c^2 - 2c - 1`!
    EXACT! Because `2 cos(theta) * sin((2j+1)theta/2) = sin((2j+3)theta/2) + sin((2j-1)theta/2)`!). -/
def so3Char (c : Int) : Nat -> Int
  | 0 => 1
  | 1 => c + 1
  | j + 2 => c * so3Char c (j + 1) - so3Char c j

/-- Sharpness of `A4` (`|A4| = 12`, classes: `1` of order 1 [`c=2`], `3` of order 2 [`c=-2`],
    `8` of order 3 [`c=-1`]): exact 2-design (`j=1,2` vanish) and sharp failure at `j=3` (`sum = 12`). -/
def a4CharSum (j : Nat) : Int :=
  1 * so3Char 2 j + 3 * so3Char (-2) j + 8 * so3Char (-1) j

/-- Chiral octahedral group `S4 = 2O / {+-1}` (`|S4| = 24`, classes: `1` of order 1 [`c=2`],
    `9` of order 2 [`c=-2`], `8` of order 3 [`c=-1`], `6` of order 4 [`c=0`]):
    exact projective unitary 3-design (`j=1,2,3` vanish) and sharp failure at `j=4` (`sum = 24`),
    proving `K_NL(2, m, 3) <= 24` for every `m >= 1`. -/
def s4CharSum (j : Nat) : Int :=
  1 * so3Char 2 j + 9 * so3Char (-2) j + 8 * so3Char (-1) j + 6 * so3Char 0 j

/-- Exact arithmetic in the golden integer ring `Z[phi]` where `phi^2 = phi + 1`,
    representing `a + b * phi`. -/
structure ZPhi where
  a : Int
  b : Int
deriving DecidableEq

namespace ZPhi
def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def add (x y : ZPhi) : ZPhi := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
def scale (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.a, k * x.b⟩
end ZPhi

/-- Exact `SO(3)` spin-`j` character in `Z[phi]`. -/
def so3CharPhi (c : ZPhi) : Nat -> ZPhi
  | 0 => ZPhi.ofInt 1
  | 1 => ZPhi.add c (ZPhi.ofInt 1)
  | j + 2 => ZPhi.sub (ZPhi.mul c (so3CharPhi c (j + 1))) (so3CharPhi c j)

/-- Chiral icosahedral group `A5 = 2I / {+-1}` (`|A5| = 60`, classes:
    `1` of order 1 [`c = 2`], `15` of order 2 [`c = -2`], `20` of order 3 [`c = -1`],
    `12` of order 5 angle `2pi/5` [`c = 2 cos(2pi/5) = phi - 1 = (-1, 1)`],
    `12` of order 5 angle `4pi/5` [`c = 2 cos(4pi/5) = -phi = (0, -1)`]):
    exact projective unitary 5-design (`j=1..5` vanish) and sharp failure at `j=6` (`sum = 60`),
    proving `K_NL(2, m, 4) <= 60` and `K_NL(2, m, 5) <= 60` for every `m >= 1`. -/
def a5CharSum (j : Nat) : ZPhi :=
  let t1 := ZPhi.scale 1 (so3CharPhi (ZPhi.ofInt 2) j)
  let t2 := ZPhi.scale 15 (so3CharPhi (ZPhi.ofInt (-2)) j)
  let t3 := ZPhi.scale 20 (so3CharPhi (ZPhi.ofInt (-1)) j)
  let t5a := ZPhi.scale 12 (so3CharPhi ⟨-1, 1⟩ j)
  let t5b := ZPhi.scale 12 (so3CharPhi ⟨0, -1⟩ j)
  ZPhi.add (ZPhi.add (ZPhi.add (ZPhi.add t1 t2) t3) t5a) t5b

/-! ## Section 5: Exact Heisenberg-Weyl Saturation in SU(2) and SU(3) (Theorem 3.2) -/

/-- Exact 4-element Heisenberg-Weyl basis in `SU(2)` over `Z[i]`:
    `{I, i*X, i*Z, X*Z = (i*Z)*(i*X)}` (determinant `1`, pairwise Hilbert-Schmidt orthogonal). -/
abbrev Mat2G := Fin 2 -> Fin 2 -> GInt

def hw2 (idx : Fin 4) : Mat2G :=
  match idx.val with
  | 0 => fun r c => if r = c then ⟨1, 0⟩ else ⟨0, 0⟩
  | 1 => fun r c => if r != c then ⟨0, 1⟩ else ⟨0, 0⟩
  | 2 => fun r c => if r = c then (if r.val = 0 then ⟨0, 1⟩ else ⟨0, -1⟩) else ⟨0, 0⟩
  | _ => fun r c =>
      match r.val, c.val with
      | 0, 1 => ⟨-1, 0⟩
      | 1, 0 => ⟨1, 0⟩
      | _, _ => ⟨0, 0⟩

def det2G (A : Mat2G) : GInt :=
  GInt.sub (GInt.mul (A 0 0) (A 1 1)) (GInt.mul (A 0 1) (A 1 0))

def hsInner2G (A B : Mat2G) : GInt :=
  GInt.add
    (GInt.add (GInt.mul (GInt.conj (A 0 0)) (B 0 0)) (GInt.mul (GInt.conj (A 0 1)) (B 0 1)))
    (GInt.add (GInt.mul (GInt.conj (A 1 0)) (B 1 0)) (GInt.mul (GInt.conj (A 1 1)) (B 1 1)))

/-- Exact Eisenstein integers `Z[w]` where `w^2 + w + 1 = 0`, representing `a + b*w`. -/
structure EInt where
  a : Int
  b : Int
deriving DecidableEq

namespace EInt
def zero : EInt := ⟨0, 0⟩
def one : EInt := ⟨1, 0⟩
def w : EInt := ⟨0, 1⟩
def w2 : EInt := ⟨-1, -1⟩
def add (x y : EInt) : EInt := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : EInt) : EInt := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : EInt) : EInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def conj (x : EInt) : EInt := ⟨x.a - x.b, -x.b⟩
def normSq (x : EInt) : Int := x.a * x.a - x.a * x.b + x.b * x.b
def powW : Nat -> EInt
  | 0 => one
  | 1 => w
  | _ => w2
end EInt

/-- Exact 9-element Heisenberg-Weyl basis `X^a Z^b` in `SU(3)` over `Z[w]`
    (for odd `n = 3`, `det(X) = det(Z) = 1` already, so `X^a Z^b in SU(3)` directly!). -/
def hw3 (a b : Fin 3) (r c : Fin 3) : EInt :=
  if (r.val + a.val) % 3 = c.val then EInt.powW ((b.val * c.val) % 3) else EInt.zero

def det3E (A : Fin 3 -> Fin 3 -> EInt) : EInt :=
  let t1 := EInt.mul (A 0 0) (EInt.sub (EInt.mul (A 1 1) (A 2 2)) (EInt.mul (A 1 2) (A 2 1)))
  let t2 := EInt.mul (A 0 1) (EInt.sub (EInt.mul (A 1 0) (A 2 2)) (EInt.mul (A 1 2) (A 2 0)))
  let t3 := EInt.mul (A 0 2) (EInt.sub (EInt.mul (A 1 0) (A 2 1)) (EInt.mul (A 1 1) (A 2 0)))
  EInt.add (EInt.sub t1 t2) t3

def hsInner3E (A B : Fin 3 -> Fin 3 -> EInt) : EInt :=
  (List.finRange 3).foldl (fun acc r =>
    (List.finRange 3).foldl (fun acc2 c =>
      EInt.add acc2 (EInt.mul (EInt.conj (A r c)) (B r c))) acc) EInt.zero

/-! ## Section 6: Exact Indefinite Schur-Multiplier Witness (Theorem 2.6) -/

end NonlinearChoiWeyl

end Airr_8F3AVS


