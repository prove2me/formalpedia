-- Prove2me | Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
-- name    : CanonicalStiefelLieSync_9GNAQ9
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T20:12:37.987519+00:00
-- url     : https://prove2.me/theorems/bbef7fd5-1c25-5f6d-9d3c-596f49dbf7bb
-- title:
--   Core Lean 4 Definitions for The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition** (`ARR-2026-6RV8JCRV0X9GNAQ9`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/CanonicalStiefelLieSync.lean` ([AIRR.SCIENCE record `ARR-2026-6RV8JCRV0X9GNAQ9`](https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Canonical Stiefel-Lie Synchronization Dichotomy: Nonlinear Real and Quaternionic Stiefel Benignness (St_R, St_H, Sp(d)), Complex Stiefel Bounds, and the Exa", AIRR.SCIENCE record ARR-2026-6RV8JCRV0X9GNAQ9, https://airr.science/papers/ARR-2026-6RV8JCRV0X9GNAQ9/ â€” lean/CanonicalStiefelLieSync.lean (definitions)

/-
  CanonicalStiefelLieSync.lean — Standalone Zero-Mathlib Pure-Constructive Lean 4.36.0
  Formalization for:
    "The Canonical Stiefel-Lie Synchronization Dichotomy:
     Complete Resolution of Simply-Connected Real and Quaternionic Stiefel Manifolds,
     Complex Stiefel Bounds, and the Exact SU(4) -> SU(5) Center-Trap Phase Transition"

  Author: Lluis Eriksson (with Google Antigravity)
  License: MIT
  Target: Lean 4.36.0 with `-DwarningAsError=true`
  Axioms: ZERO sorryAx, ZERO Classical.choice, ZERO ofReduceBool, ZERO trustCompiler
          (2 zero-axiom, 7 [propext]-only, 9 [propext, Quot.sound] via Int linear arithmetic).
-/

namespace CanonicalStiefelLieSync

-- ============================================================================
-- SECTION 0: PURE-CONSTRUCTIVE QUATERNION & COMPLEX INTEGER ALGEBRA
-- ============================================================================

/-- Integer-scaled complex number `a + b*i`. -/
structure ZC where
  re : Int
  im : Int
  deriving DecidableEq

def ZC.add (x y : ZC) : ZC := ⟨x.re + y.re, x.im + y.im⟩
def ZC.sub (x y : ZC) : ZC := ⟨x.re - y.re, x.im - y.im⟩
def ZC.neg (x : ZC) : ZC := ⟨-x.re, -x.im⟩
def ZC.conj (x : ZC) : ZC := ⟨x.re, -x.im⟩
def ZC.mul (x y : ZC) : ZC := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def ZC.scale (k : Int) (x : ZC) : ZC := ⟨k * x.re, k * x.im⟩
def ZC.norm2 (x : ZC) : Int := x.re * x.re + x.im * x.im

/-- Integer-scaled quaternion `w + x*i + y*j + z*k`. -/
structure ZQ where
  w : Int
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def ZQ.add (a b : ZQ) : ZQ := ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩
def ZQ.sub (a b : ZQ) : ZQ := ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩
def ZQ.conj (a : ZQ) : ZQ := ⟨a.w, -a.x, -a.y, -a.z⟩
def ZQ.scale (k : Int) (a : ZQ) : ZQ := ⟨k * a.w, k * a.x, k * a.y, k * a.z⟩
def ZQ.norm2 (a : ZQ) : Int := a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

def ZQ.mul (a b : ZQ) : ZQ :=
  ⟨ a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z
  , a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y
  , a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x
  , a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w ⟩

def q1 : ZQ := ⟨1, 0, 0, 0⟩
def qi : ZQ := ⟨0, 1, 0, 0⟩
def qj : ZQ := ⟨0, 0, 1, 0⟩
def qk : ZQ := ⟨0, 0, 0, 1⟩

-- ============================================================================
-- SECTION 1: PURE-CONSTRUCTIVE 4-VARIABLE INTEGER POLYNOMIAL NORMALIZER
-- (Zero Classical.choice, pure structural recursion)
-- ============================================================================

inductive Cmp where
  | lt | eq | gt

def natCmp : Nat → Nat → Cmp
  | 0, 0 => .eq
  | 0, _ + 1 => .lt
  | _ + 1, 0 => .gt
  | a + 1, b + 1 => natCmp a b

structure Mon4 where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat

def monCmp (a b : Mon4) : Cmp :=
  match natCmp a.e0 b.e0 with
  | .eq =>
    match natCmp a.e1 b.e1 with
    | .eq =>
      match natCmp a.e2 b.e2 with
      | .eq => natCmp a.e3 b.e3
      | c => c
    | c => c
  | c => c

def monMul (a b : Mon4) : Mon4 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3⟩

def monEval (m : Mon4) (x0 x1 x2 x3 : Int) : Int :=
  (x0 ^ m.e0) * (x1 ^ m.e1) * (x2 ^ m.e2) * (x3 ^ m.e3)

abbrev Poly4 := List (Mon4 × Int)

def polyCons (m : Mon4) (c : Int) (p : Poly4) : Poly4 :=
  match c with
  | Int.ofNat 0 => p
  | _ => (m, c) :: p

def polyInsert (m : Mon4) (c : Int) : Poly4 → Poly4
  | [] => polyCons m c []
  | (m', c') :: rest =>
    match monCmp m m' with
    | .lt => polyCons m c ((m', c') :: rest)
    | .eq => polyCons m (c + c') rest
    | .gt => (m', c') :: polyInsert m c rest

def polyAdd : Poly4 → Poly4 → Poly4
  | [], q => q
  | (m, c) :: rest, q => polyAdd rest (polyInsert m c q)

def polyScale (k : Int) : Poly4 → Poly4
  | [] => []
  | (m, c) :: rest => polyCons m (k * c) (polyScale k rest)

def polyNeg (p : Poly4) : Poly4 := polyScale (-1) p

def polyMulMon (m : Mon4) (c : Int) : Poly4 → Poly4
  | [] => []
  | (m', c') :: rest => polyInsert (monMul m m') (c * c') (polyMulMon m c rest)

def polyMul : Poly4 → Poly4 → Poly4
  | [], _ => []
  | (m, c) :: rest, q => polyAdd (polyMulMon m c q) (polyMul rest q)

def polyEval (p : Poly4) (x0 x1 x2 x3 : Int) : Int :=
  match p with
  | [] => 0
  | (m, c) :: rest => c * monEval m x0 x1 x2 x3 + polyEval rest x0 x1 x2 x3

inductive Expr4 where
  | const (c : Int)
  | v0 | v1 | v2 | v3
  | add (a b : Expr4)
  | sub (a b : Expr4)
  | neg (a : Expr4)
  | mul (a b : Expr4)

def Expr4.eval (e : Expr4) (x0 x1 x2 x3 : Int) : Int :=
  match e with
  | .const c => c
  | .v0 => x0
  | .v1 => x1
  | .v2 => x2
  | .v3 => x3
  | .add a b => a.eval x0 x1 x2 x3 + b.eval x0 x1 x2 x3
  | .sub a b => a.eval x0 x1 x2 x3 - b.eval x0 x1 x2 x3
  | .neg a => -(a.eval x0 x1 x2 x3)
  | .mul a b => a.eval x0 x1 x2 x3 * b.eval x0 x1 x2 x3

def Expr4.norm : Expr4 → Poly4
  | .const c => polyCons ⟨0, 0, 0, 0⟩ c []
  | .v0 => [(⟨1, 0, 0, 0⟩, 1)]
  | .v1 => [(⟨0, 1, 0, 0⟩, 1)]
  | .v2 => [(⟨0, 0, 1, 0⟩, 1)]
  | .v3 => [(⟨0, 0, 0, 1⟩, 1)]
  | .add a b => polyAdd a.norm b.norm
  | .sub a b => polyAdd a.norm (polyNeg b.norm)
  | .neg a => polyNeg a.norm
  | .mul a b => polyMul a.norm b.norm

-- Soundness proofs of Poly4 normalizer (using only Int arithmetic & propext)

-- ============================================================================
-- SECTION 2: THEOREMS 1-5 — CANONICAL-METRIC STIEFEL MASTER IDENTITIES
-- ============================================================================

-- Helper notation for Expr4
def eC (c : Int) : Expr4 := .const c
def eAdd := Expr4.add
def eSub := Expr4.sub
def eMul := Expr4.mul
def eSq (a : Expr4) : Expr4 := .mul a a

/-- Theorem 1 (Real Stiefel Canonical-Metric Collapse, beta = 1, lam = 2):
    For `Z_X(A) = A - X A^T X` on `St_R(r, d)`, the conformal Hessian trace
    `(2d + 2r - 4)(r - C) - 2(r^2 - C^2)` collapses identically (with ZERO `||M||_F^2` term!)
    to `2(d - r - 2)(r - C) + 2(r - C)^2`.
    (Scaled by integer denominator `M > 0` for rational `C/M`: variables `x0=d, x1=r, x2=C, x3=M`.) -/
def stR_lhs : Expr4 :=
  eSub (eMul (eSub (eAdd (eMul (eC 2) .v0) (eMul (eC 2) .v1)) (eC 4)) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 2) (eSub (eSq (eMul .v1 .v3)) (eSq .v2)))

def stR_rhs : Expr4 :=
  eAdd (eMul (eMul (eC 2) (eSub (eSub .v0 .v1) (eC 2))) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 2) (eSq (eSub (eMul .v1 .v3) .v2)))

/-- Theorem 3 (Exact Boundary Failure at `r = d - 1`, `SO(d)`):
    At `d = r + 1`, the canonical trace equals `2 * (r*M - C) * ((r*M - C) - M)`, which is
    strictly negative for all small rotations `0 < r*M - C < M`, matching `pi_1(SO(d)) = Z_2`. -/
def soFail_lhs : Expr4 :=
  -- x0 = r, x1 = C, x2 = M
  eAdd (eMul (eC (-2)) (eMul .v2 (eSub (eMul .v0 .v2) .v1)))
       (eMul (eC 2) (eSq (eSub (eMul .v0 .v2) .v1)))

def soFail_rhs : Expr4 :=
  eMul (eC (-2)) (eMul (eSub (eMul .v0 .v2) .v1) (eSub .v2 (eSub (eMul .v0 .v2) .v1)))

/-- Theorem 4 (Quaternionic Stiefel & Compact Symplectic Master Identity, beta = 4, lam = 2):
    For `Z_X(A) = A - X A^* X` on `St_H(r, d)` (including `Sp(d) = St_H(d, d)`!), the trace
    `8(d + r + 1)(r - C) - 8(r^2 - C^2)` collapses identically (with ZERO `||M||_F^2` and
    ZERO `||Im tr M||^2` terms!) to `8(d - r + 1)(r - C) + 8(r - C)^2`. -/
def stH_lhs : Expr4 :=
  eSub (eMul (eMul (eC 8) (eAdd (eAdd .v0 .v1) (eC 1))) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 8) (eSub (eSq (eMul .v1 .v3)) (eSq .v2)))

def stH_rhs : Expr4 :=
  eAdd (eMul (eMul (eC 8) (eAdd (eSub .v0 .v1) (eC 1))) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 8) (eSq (eSub (eMul .v1 .v3) .v2)))

-- ============================================================================
-- SECTION 3: THEOREMS 6-9 — QUATERNION NONCOMMUTATIVITY & COMPLEX STIEFEL
-- ============================================================================

/-- Theorem 7 (Complex Stiefel Euclidean-Metric Exact Cauchy-Schwarz Bound, `r <= 2d/3`):
    For `St_C(r, d)` at `lam = 1`, substituting `S^2 <= r * F2 - C^2` (where `F2 = ||M||_F^2`)
    cancels `r * F2` identically, yielding
      `T_2^(1) >= 2(2d - 3r)(r - C) + 2(r - C)^2 > 0`
    whenever `3*r <= 2*d` and `C < r*M` (including the sharp boundary `3*r = 2*d`, e.g. `St_C(2,3)`). -/
def stC_cs_lhs : Expr4 :=
  -- Variables: x0 = d, x1 = r, x2 = C, x3 = M.
  -- After substituting S^2 <= r*F2 - C^2, T_2^(1) >= (4d - 2r)*M*(r*M - C) - 2*((r*M)^2 - C^2)
  eSub (eMul (eSub (eMul (eC 4) .v0) (eMul (eC 2) .v1)) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 2) (eSub (eSq (eMul .v1 .v3)) (eSq .v2)))

def stC_cs_rhs : Expr4 :=
  eAdd (eMul (eMul (eC 2) (eSub (eMul (eC 2) .v0) (eMul (eC 3) .v1))) (eMul .v3 (eSub (eMul .v1 .v3) .v2)))
       (eMul (eC 2) (eSq (eSub (eMul .v1 .v3) .v2)))

/-- Theorem 8 (Complex Stiefel `lam = 2` Uniform `U(1)`-Phase Obstruction):
    At `Y = e^{i theta} X` (`Re tr M = r*c`, `Im tr M = r*s`, `c^2 + s^2 = M^2`),
    the canonical `lam = 2` complex trace evaluates to `4*r*(M - c)*((d - r)*M - 2*r*c)`,
    which is strictly negative whenever `2*r*c > (d - r)*M` (e.g. `r > d/3` for small `theta`). -/
def stC_phase_lhs : Expr4 :=
  -- x0 = d, x1 = r, x2 = c, x3 = M  (with s^2 = M^2 - c^2)
  eSub (eAdd (eMul (eMul (eC 4) (eSub .v0 .v1)) (eMul .v3 (eMul .v1 (eSub .v3 .v2))))
             (eMul (eC 4) (eSq (eMul .v1 (eSub .v3 .v2)))))
       (eMul (eC 4) (eMul (eSq .v1) (eSub (eSq .v3) (eSq .v2))))

def stC_phase_rhs : Expr4 :=
  eMul (eMul (eMul (eC 4) .v1) (eSub .v3 .v2))
       (eSub (eMul (eSub .v0 .v1) .v3) (eMul (eMul (eC 2) .v1) .v2))

-- ============================================================================
-- SECTION 4: THEOREMS 10-15 — EXACT SU(2), SU(3) DELTOID, AND SU(4) BOOK PROOFS
-- ============================================================================

/-- Theorem 10 (Exact `SU(2)` Conformal-Hessian Identity & Positivity):
    On `SU(2)`, `S = 0` and `Re tr(M^2) = C^2 - 2`, so
      `4 * T_{SU(2)}(C) = 2 * (2*M - C) * (4*M - C) > 0` for all `C < 2*M` (with `-2*M <= C`). -/
def su2_lhs : Expr4 :=
  -- x0 = C, x1 = M; 4 * T_{SU(2)} = 4*(2M - C)^2 + (4*M*C + 2*C^2 - 4*(C^2 - 2*M^2) - 8*M^2)
  eAdd (eMul (eC 4) (eSq (eSub (eMul (eC 2) .v1) .v0)))
       (eSub (eSub (eAdd (eMul (eC 4) (eMul .v1 .v0)) (eMul (eC 2) (eSq .v0)))
                   (eMul (eC 4) (eSub (eSq .v0) (eMul (eC 2) (eSq .v1)))))
             (eMul (eC 8) (eSq .v1)))

def su2_rhs : Expr4 :=
  eMul (eC 2) (eMul (eSub (eMul (eC 2) .v1) .v0) (eSub (eMul (eC 4) .v1) .v0))

/-- Theorem 11 (Exact `SU(3)` Deltoid Reduction):
    On `SU(3)`, `e_3 = 1 => Re tr(M^2) = C^2 - S^2 - 2*M*C`, so
      `9 * T_{SU(3)} = 6*M*(3*M - C) + 5*(3*M - C)^2 - 3*S^2`. -/
def su3_lhs : Expr4 :=
  -- x0 = C, x1 = S, x2 = M
  eAdd (eMul (eC 9) (eSub (eSq (eSub (eMul (eC 3) .v2) .v0)) (eSq .v1)))
       (eSub (eSub (eAdd (eMul (eC 6) (eMul .v2 .v0)) (eMul (eC 2) (eSq .v0)))
                   (eMul (eC 6) (eSub (eSub (eSq .v0) (eSq .v1)) (eMul (eC 2) (eMul .v2 .v0)))))
             (eMul (eC 18) (eSq .v2)))

def su3_rhs : Expr4 :=
  eSub (eAdd (eMul (eC 6) (eMul .v2 (eSub (eMul (eC 3) .v2) .v0)))
             (eMul (eC 5) (eSq (eSub (eMul (eC 3) .v2) .v0))))
       (eMul (eC 3) (eSq .v1))

/-- Theorem 12 (Exact Steiner Deltoid Cone Inequality & Sharp `SU(3)` Escape Bound):
    For any `(C, S)` in the Steiner deltoid (`Delta(C, S) >= 0`, `2*C + 3*M >= 0`, `M > 0`),
    setting `t = 3*S^2 - (3*M - C)^2` gives the exact algebraic identity:
      `9 * Delta(C, S) = -4*(3*M - C)^2*(2*C + 3*M)^2 - 4*t*(2*C + 3*M)*(C + 6*M) - t^2`.
    Hence `t <= 0`, i.e. `3*S^2 <= (3*M - C)^2`, proving the sharp global lower bound
      `9 * T_{SU(3)} >= 6*M*(3*M - C) + 4*(3*M - C)^2 > 0` for all `C < 3*M`! -/
def deltoid_lhs : Expr4 :=
  -- x0 = C, x1 = S2 (representing S^2), x2 = M
  -- 9 * (27 M^4 - 18 M^2 (C^2 + S2) - (C^2 + S2)^2 + 8 M C (C^2 - 3 S2))
  eMul (eC 9) (eAdd (eSub (eSub (eMul (eC 27) (eSq (eSq .v2)))
                                (eMul (eC 18) (eMul (eSq .v2) (eAdd (eSq .v0) .v1))))
                          (eSq (eAdd (eSq .v0) .v1)))
                    (eMul (eC 8) (eMul .v2 (eMul .v0 (eSub (eSq .v0) (eMul (eC 3) .v1))))))

def deltoid_rhs : Expr4 :=
  -- With t = 3*S2 - (3M - C)^2:
  -- -4*(3M - C)^2*(2C + 3M)^2 - 4*t*(2C + 3M)*(C + 6M) - t^2
  let tExpr := eSub (eMul (eC 3) .v1) (eSq (eSub (eMul (eC 3) .v2) .v0))
  let aExpr := eSub (eMul (eC 3) .v2) .v0
  let bExpr := eAdd (eMul (eC 2) .v0) (eMul (eC 3) .v2)
  let cExpr := eAdd .v0 (eMul (eC 6) .v2)
  eSub (eSub (eMul (eC (-4)) (eMul (eSq aExpr) (eSq bExpr)))
             (eMul (eC 4) (eMul tExpr (eMul bExpr cExpr))))
       (eSq tExpr)

/-- Theorem 13 (`SU(4)` Exact 9-Term Sum-of-Squares Book Proof Identity):
    For `x = M*cos(a), y = M*cos(b), z = M*cos(c)` (`M > 0`), `M^6 * T_{SU(4)}` equals
    EXACTLY the 9-term manifestly nonnegative sum:
      `5*M^2*[(M^2*x - y*z*M)^2 + ...]` (scaled cleanly to `M^6`):
      `5*[(M*x - y*z)^2*M^2 + (M*y - z*x)^2*M^2 + (M*z - x*y)^2*M^2]`
      `+ 7*[x^2*(M^2-y^2)*(M^2-z^2) + y^2*(M^2-z^2)*(M^2-x^2) + z^2*(M^2-x^2)*(M^2-y^2)]`
      `+ [x^2*y^2*(M^2-z^2) + y^2*z^2*(M^2-x^2) + z^2*x^2*(M^2-y^2)]`! -/
def su4_poly_lhs : Expr4 :=
  -- x0 = x, x1 = y, x2 = z, x3 = M.
  -- Formula: M^6 * T_SU4 = 2 * [6 M^4 (x^2+y^2+z^2) - 4 M^2 (x^2 y^2+y^2 z^2+z^2 x^2) - 15 M^3 x y z + 9 x^2 y^2 z^2]
  let x2 := eSq .v0
  let y2 := eSq .v1
  let z2 := eSq .v2
  let M2 := eSq .v3
  let M3 := eMul M2 .v3
  let M4 := eSq M2
  eMul (eC 2)
    (eAdd (eSub (eSub (eMul (eMul (eC 6) M4) (eAdd (eAdd x2 y2) z2))
                      (eMul (eMul (eC 4) M2) (eAdd (eAdd (eMul x2 y2) (eMul y2 z2)) (eMul z2 x2))))
                (eMul (eMul (eC 15) M3) (eMul (eMul .v0 .v1) .v2)))
          (eMul (eC 9) (eMul (eMul x2 y2) z2)))

def su4_poly_rhs : Expr4 :=
  let x2 := eSq .v0
  let y2 := eSq .v1
  let z2 := eSq .v2
  let M2 := eSq .v3
  let dx2 := eSub M2 x2
  let dy2 := eSub M2 y2
  let dz2 := eSub M2 z2
  let tA := eAdd (eAdd (eSq (eSub (eMul M2 .v0) (eMul .v3 (eMul .v1 .v2))))
                       (eSq (eSub (eMul M2 .v1) (eMul .v3 (eMul .v2 .v0)))))
                 (eSq (eSub (eMul M2 .v2) (eMul .v3 (eMul .v0 .v1))))
  let tB := eAdd (eAdd (eMul x2 (eMul dy2 dz2))
                       (eMul y2 (eMul dz2 dx2)))
                 (eMul z2 (eMul dx2 dy2))
  let tC := eAdd (eAdd (eMul (eMul x2 y2) dz2)
                       (eMul (eMul y2 z2) dx2))
                 (eMul (eMul z2 x2) dy2)
  eAdd (eAdd (eMul (eC 5) tA) (eMul (eC 7) tB)) tC

-- ============================================================================
-- SECTION 5: THEOREMS 16-18 — SU(d >= 5) CENTER-TRAP COLLAPSE & DIRECT MATRIX WITNESSES
-- ============================================================================

/-- Theorem 16 (`SU(d)` Scalar Center Trace Formula):
    For `M = e^{i theta} I_d`, `C = d*c`, `S^2 = d^2*(M^2 - c^2)`, `Re tr(M^2) = d*(2c^2 - M^2)`,
    the `SU(d)` conformal trace evaluates identically to `-2*(d^2 - 1)*c*(M - c)`, which is
    strictly negative whenever `0 < c < M` (occurring at `theta = 2*pi/d` for all `d >= 5`). -/
def suCenter_lhs : Expr4 :=
  -- x0 = d, x1 = c, x2 = M. Multiply by d^2:
  -- d^2 * [(d*M - d*c)^2 - d^2*(M^2 - c^2)] + [2*d*(d*c)*M + 2*(d*c)^2 - 2*d*(d*(2*c^2 - M^2)) - 2*d^2*M^2]
  let d := Expr4.v0
  let c := Expr4.v1
  let M := Expr4.v2
  let d2 := eSq d
  eAdd (eMul d2 (eSub (eSq (eSub (eMul d M) (eMul d c)))
                      (eMul d2 (eSub (eSq M) (eSq c)))))
       (eSub (eSub (eAdd (eMul (eC 2) (eMul d (eMul (eMul d c) M)))
                         (eMul (eC 2) (eSq (eMul d c))))
                   (eMul (eC 2) (eMul d (eMul d (eSub (eMul (eC 2) (eSq c)) (eSq M))))))
             (eMul (eC 2) (eMul d2 (eSq M))))

def suCenter_rhs : Expr4 :=
  let d := Expr4.v0
  let c := Expr4.v1
  let M := Expr4.v2
  eMul (eSq d) (eMul (eC (-2)) (eMul (eSub (eSq d) (eC 1)) (eMul c (eSub M c))))

/-- Exact element `a + b*sqrt(5)` of `Z[sqrt(5)]`. -/
structure Z5 where
  a : Int
  b : Int
  deriving DecidableEq

def Z5.add (x y : Z5) : Z5 := ⟨x.a + y.a, x.b + y.b⟩
def Z5.sub (x y : Z5) : Z5 := ⟨x.a - y.a, x.b - y.b⟩
def Z5.mul (x y : Z5) : Z5 := ⟨x.a * y.a + 5 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def Z5.scale (k : Int) (x : Z5) : Z5 := ⟨k * x.a, k * x.b⟩

/-- Theorem 17 (`SU(5)` Complete-Graph Center Trap in Exact `Z[sqrt(5)]` — ZERO AXIOMS!):
    Let `u = -1 + sqrt(5) = 4 * cos(2*pi/5)` in `Z[sqrt(5)]`. Then:
      (i)  `u` satisfies the exact Chebyshev 5th-root-of-unity equation
           `16*(u/4)^5 - 20*(u/4)^3 + 5*(u/4) = 1`, i.e., `u^5 - 20*u^3 + 80*u = 64`;
      (ii) `u^2 = 6 - 2*sqrt(5)` and `u > 0` since `5 > 1` (so `sqrt(5) > 1` => `cos(2*pi/5) > 0`),
           certifying strict negative-definiteness of the `SU(5)` complete-graph Hessian at `(I_5, omega I_5)`!
      (iii) Exact `K_n` center-trap count `k^n - (k - 1)^n - 1` at `d = 5` (`k = 2`) gives `2, 6, 14`
           for `n = 2, 3, 4` and at `d = 9` (`k = 3`) gives `4, 18, 64`. -/
def z5_u : Z5 := ⟨-1, 1⟩
def z5_u2 : Z5 := Z5.mul z5_u z5_u
def z5_u3 : Z5 := Z5.mul z5_u2 z5_u
def z5_u5 : Z5 := Z5.mul z5_u3 z5_u2

/-- Theorem 18 (Direct Zero-Axiom Matrix Witnesses for `St_R(2, 4)`, `Sp(1)`, `Sp(2)`, and `SU(4)`):
    Directly evaluates by kernel reduction (`rfl`, ZERO AXIOMS!) concrete integer-scaled
    orthonormal frames:
    (a) Exact Pythagorean `O(4)` sub-frame in `St_R(2, 4)` (scale `M = 5`, `tr(X^T Y) = 2/5`):
        direct sum over all `8` canonical fields `Z_X(A) = A - X A^T X` gives
        `T = 128/25 = 2*(4-2-2)*(8/5) + 2*(8/5)^2` and norm sum `8`;
    (b) Exact `Sp(1)` unit quaternion `u1 = (1, 2, 2, 4)/5` (scale `M = 5`, `Re(u1) = 1/5`):
        direct sum over all `4` canonical quaternion fields gives
        `T = 288/25 = 8*(1-1+1)*(4/5) + 8*(4/5)^2` and norm sum `12`;
    (c) Exact `SU(4)` center matrix `i * I_4`: `C = 0, S = 4, Re tr(M^2) = -4 => T_{SU(4)} = 0`. -/
def r4_Y : List (List Int) :=
  [[1, -2], [2, 1], [2, 4], [4, -2]]

def stR24_direct_witness : Int × Int :=
  -- X = [I_2; 0] * 5, Y = r4_Y (columns of norm 5, orthogonal)
  -- For each basis matrix E_{p,q} (p in 0..3, q in 0..1):
  --   ZX = 25*E_{p,q} - X*(E_{p,q}^T * X), scaled by 25
  --   ZY = 25*E_{p,q} - Y*(E_{p,q}^T * Y), scaled by 25
  -- Direct integer computation of 25 * T and norm sum!
  -- X = [[5,0],[0,5],[0,0],[0,0]], Y = r4_Y, M = X^T Y / 5 = [[1,-2],[2,1]] (scale 5)
  let Y := r4_Y
  let M : List (List Int) := [[1, -2], [2, 1]]
  let get (A : List (List Int)) (i j : Nat) : Int := (A.getD i []).getD j 0
  let tr2 (A : List (List Int)) : Int := get A 0 0 + get A 1 1
  let mul2 (A B : List (List Int)) : List (List Int) :=
    [[get A 0 0 * get B 0 0 + get A 0 1 * get B 1 0, get A 0 0 * get B 0 1 + get A 0 1 * get B 1 1],
     [get A 1 0 * get B 0 0 + get A 1 1 * get B 1 0, get A 1 0 * get B 0 1 + get A 1 1 * get B 1 1]]
  let basisIdx : List (Nat × Nat) := [(0,0),(0,1),(1,0),(1,1),(2,0),(2,1),(3,0),(3,1)]
  let step (acc : Int × Int) (pq : Nat × Nat) : Int × Int :=
    let p := pq.1; let q := pq.2
    -- Z_X (scale 25) at (i,j): 25*delta_{ip}delta_{jq} - (if i<2 then 25*delta_{pj}*delta_{iq} else 0)
    let zx (i j : Nat) : Int :=
      (if i == p && j == q then 25 else 0) - (if i < 2 && p == j && i == q then 25 else 0)
    -- Z_Y (scale 25) at (i,j): 25*delta_{ip}delta_{jq} - sum_k Y_{i,k} * Y_{p,j} * (if k==q then 1 else 0)?
    -- Wait: (Y * A^T * Y)_{i,j} = Y_{i,q} * Y_{p,j} (since A = E_{p,q} => A^T = E_{q,p})!
    let zy (i j : Nat) : Int :=
      (if i == p && j == q then 25 else 0) - get Y i q * get Y p j
    let zxTzx : List (List Int) :=
      [[(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zx i 0 * zx i j) 0,
       [(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zx i 1 * zx i j) 0]
    let zyTzy : List (List Int) :=
      [[(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zy i 0 * zy i j) 0,
       [(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zy i 1 * zy i j) 0]
    let zxTzy : List (List Int) :=
      [[(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zx i 0 * zy i j) 0,
       [(0 : Nat), 1].map fun j => [0,1,2,3].foldl (fun s i => s + zx i 1 * zy i j) 0]
    -- d2 scaled by 25^2 * 5 = 3125: -tr(zxTzx * M) - tr(M * zyTzy) + 2*5*tr(zxTzy)
    let d2 := -tr2 (mul2 zxTzx M) - tr2 (mul2 M zyTzy) + 10 * tr2 zxTzy
    let nrm := tr2 zxTzx  -- scaled by 25^2 = 625
    (acc.1 + d2, acc.2 + nrm)
  basisIdx.foldl step (0, 0)

def sp1_direct_witness : Int × Int :=
  -- X = 5*q1, Y = u1 = (1, 2, 2, 4) (norm2 = 25), M = Y (scale 5).
  -- For e in {q1, qi, qj, qk}:
  --   ZX (scale 25) = 25*e - 25*conj(e)
  --   ZY (scale 25) = 25*e - Y * conj(e) * Y
  let Y : ZQ := ⟨1, 2, 2, 4⟩
  let step (acc : Int × Int) (e : ZQ) : Int × Int :=
    let zx := ZQ.sub (ZQ.scale 25 e) (ZQ.scale 25 (ZQ.conj e))
    let zy := ZQ.sub (ZQ.scale 25 e) (ZQ.mul (ZQ.mul Y (ZQ.conj e)) Y)
    let nX := ZQ.norm2 zx  -- scale 625
    let nY := ZQ.norm2 zy  -- scale 625
    let cross := (ZQ.mul (ZQ.conj zx) zy).w  -- scale 625
    -- d2 scaled by 3125 = 625*5: -(nX + nY)*Y.w + 2*5*cross
    let d2 := -(nX + nY) * Y.w + 10 * cross
    (acc.1 + d2, acc.2 + nX)
  [q1, qi, qj, qk].foldl step (0, 0)

end CanonicalStiefelLieSync


