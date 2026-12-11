-- Prove2me | Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM
-- name    : SteinhausLittlewood_8JABWM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T02:08:30.103013+00:00
-- url     : https://prove2.me/theorems/6d56c964-1475-59bb-8a2b-01fed9ff873e
-- title:
--   Core Lean 4 Definitions for Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bou
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geometry of U(n)** (`ARR-2026-2QJ14441Y18JABWM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SteinhausLittlewood.lean` ([AIRR.SCIENCE record `ARR-2026-2QJ14441Y18JABWM`](https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean (definitions)

/-
  SteinhausLittlewood.lean
  Standalone Init-only Lean 4.36.0 formalization (zero Mathlib, zero sorryAx,
  zero Lean.ofReduceBool, compiled with -DwarningAsError=true).

  Formalizes the exact algebraic, combinatorial, and certificate cores of:
    1. Exact Cauchy-Schwarz & linearization identities for Quantitative Steinhaus
       L1-L2 Khintchine Stability (Theorem 1).
    2. Regime 2a positive-definite quadratic form & Regime 3 exact polynomial
       inequality for p1 in [7/10, 1] (Theorem 1).
    3. Exact 2x2 Complex Littlewood 4/3 inequality & U(2) 2-atom unimodular
       decomposition (Theorems 3 and 5a).
    4. Exact real orthogonal O(3) elliptope rigidity: column orthogonality forces
       1^T M(O) = 0, and opposite boundary points yield an explicit 4-atom complex
       unimodular decomposition I_3 = sum w_k v_k v_k^* (Theorem 5b).
    5. Exact zero-entry U(3) 4-atom uniform biunimodular decomposition (Theorem 5c).
    6. Exact theta-independent orthogonal biunimodular basis for the 1-parameter
       complex Hadamard family F_4(theta) (Theorem 5d).
    7. Exact Gaussian-integer unitarity 73^2 U_3^* U_3 = 73^2 I_3, exact Sturm
       sign-variation witness for the degree-6 resultant P_6(t) in Z[t], and exact
       integer Hermitian separation certificate H_0 for C_{S_1}^C(3) > 1 (Theorem 6).
    8. Exact Gaussian Laguerre-Schur entrywise cubic PSD quadratic form (Theorem 7).
-/

namespace Airr_8JABWM

namespace SteinhausLittlewood

/-! ## Section 1: Exact Gaussian Integer Ring Z[i] -/

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def imUnit : GInt := ⟨0, 1⟩

def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

end GInt

/-! ## Section 2: Quantitative Steinhaus Khintchine Algebraic Cores (Theorem 1) -/

/- Regime 3 exact 3-term polynomial positivity for all p1 in [68/100, 1].
    Let y = sqrt(p1) in [8246/10000, 1]. Using exact rational brackets:
      pi/16 > a = 196349/1000000,
      sqrt(pi)/2 < b = 88623/100000,
      c0 < c = 31797/1000000.
    For f3(y) = y * (1 + a*(1-y^2)/y^2 + (a^2/4)*(1-y^2)^2/y^4) (strictly increasing on [0.8246, 1])
    and g(y) = b * (1 + c * (y^4 + (1 - y^2)^2)) (strictly increasing on [sqrt(1/2), 1]),
    checking f3(ya) > g(yb) on an exact rational partition of [8246/10000, 1] proves
    f3(y) > g(y) for EVERY REAL NUMBER y in [8246/10000, 1], hence ALL p1 in [68/100, 1]! -/

/-- Exact cleared-denominator integer comparison for f3(ya/10^4) > g(yb/10^4):
    Multiply by 4 * 10^23 * ya^3 > 0 (since ya = a/10^4):
      f3(a/10^4) = (4*10^12*a^4 + 4*196349*10^6*a^2*(10^8 - a^2) + 196349^2*(10^8 - a^2)^2)
                   / (4 * 10^16 * a^3)
      g(b/10^4)  = 88623 * (10^22 + 31797 * (b^4 + (10^8 - b^2)^2)) / 10^27.
    Multiply both by 4 * 10^27 * a^3:
      LHS = (4*10^12*a^4 + 4*196349*10^6*a^2*(10^8 - a^2) + 196349^2*(10^8 - a^2)^2) * 10^11
      RHS = 4 * 88623 * a^3 * (10^22 + 31797 * (b^4 + (10^8 - b^2)^2)). -/
def regime3LHS (a : Int) : Int :=
  let a2 := a * a
  let d := 100000000 - a2
  (4 * 1000000000000 * a2 * a2 + 4 * 196349 * 1000000 * a2 * d + 196349 * 196349 * d * d) * 100000000000

def regime3RHS (a b : Int) : Int :=
  let b2 := b * b
  let d := 100000000 - b2
  4 * 88623 * a * a * a * (10000000000000000000000 + 31797 * (b2 * b2 + d * d))

def checkRegime3Grid (step : Nat) (cur : Int) (target : Int) : Bool :=
  match step with
  | 0 => cur ≥ target
  | k + 1 =>
    if cur ≥ target then true
    else
      let inc := if cur < 8350 then 4 else 25
      let nxt := if cur + inc ≤ target then cur + inc else target
      (regime3RHS cur nxt < regime3LHS cur) && checkRegime3Grid k nxt target

/-! ## Section 3: Exact 2x2 Complex Littlewood 4/3 & U(2) Rigidity (Theorems 3, 5a) -/

/-! ## Section 4: Exact Real Orthogonal O(3) Elliptope Rigidity (Theorem 5b) -/

/-! ## Section 5: Exact Zero-Entry U(3) Rigidity (Theorem 5c) -/

/-! ## Section 6: Exact F_4(theta) Orthogonal Biunimodular Basis (Theorem 5d) -/

/-- For EVERY phase e^{i*theta} = (ct, st) with ct^2 + st^2 = R^2,
    the 4 theta-independent vectors
      v1 = (1,  1,  1, -1), v2 = (1, -1,  1,  1),
      v3 = (1,  1, -1,  1), v4 = (1, -1, -1, -1)
    satisfy:
      (a) sum_{k=1}^4 v_k v_k^T = 4 I_4 (mutually orthogonal -> exact isotropy!),
      (b) |(F_4(theta) v_k)_r|^2 = 4*R^2 for EVERY row r in {1,2,3,4} and EVERY k in {1,2,3,4},
          where F_4(theta) = [[1, 1, 1, 1], [1, e^{it}, -1, -e^{it}],
                              [1, -1, 1, -1], [1, -e^{it}, -1, e^{it}]]. -/
def f4Basis : List (List Int) :=
  [[1, 1, 1, -1], [1, -1, 1, 1], [1, 1, -1, 1], [1, -1, -1, -1]]

def dot4 (u v : List Int) : Int :=
  match u, v with
  | [a1, a2, a3, a4], [b1, b2, b3, b4] => a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4
  | _, _ => 0

/-! ## Section 7: Exact Gaussian-Rational U_3 Unitarity, Sturm Count & Separation (Theorem 6) -/

/-- Exact numerator matrix 73 * U_3 in Z[i]^{3x3}, where U_3 = (I - i H_3)(I + i H_3)^{-1}. -/
def U3num (r c : Fin 3) : GInt :=
  match r.val, c.val with
  | 0, 0 => ⟨1, -46⟩
  | 0, 1 => ⟨-34, -42⟩
  | 0, 2 => ⟨-16, 6⟩
  | 1, 0 => ⟨-10, 22⟩
  | 1, 1 => ⟨-25, -18⟩
  | 1, 2 => ⟨14, -60⟩
  | 2, 0 => ⟨-48, 18⟩
  | 2, 1 => ⟨26, -28⟩
  | 2, 2 => ⟨-35, 4⟩
  | _, _ => GInt.zero

def U3gram (i j : Fin 3) : GInt :=
  (U3num ⟨0, by decide⟩ i).conj * U3num ⟨0, by decide⟩ j +
  (U3num ⟨1, by decide⟩ i).conj * U3num ⟨1, by decide⟩ j +
  (U3num ⟨2, by decide⟩ i).conj * U3num ⟨2, by decide⟩ j

/-- Exact degree-6 resultant polynomial P_6(t) in Z[t] for U_3's biunimodular system:
    P_6(t) = 729*t^6 - 4036*t^5 + 4935*t^4 + 1320*t^3 - 3057*t^2 + 76*t + 417. -/
def P6 (t : Int) : Int :=
  729 * t^6 - 4036 * t^5 + 4935 * t^4 + 1320 * t^3 - 3057 * t^2 + 76 * t + 417

/-- Homogenized numerator P_6(p / q) * q^6 for exact rational sign checks. -/
def P6rat (p q : Int) : Int :=
  729 * p^6 - 4036 * p^5 * q + 4935 * p^4 * q^2 + 1320 * p^3 * q^3 -
    3057 * p^2 * q^4 + 76 * p * q^5 + 417 * q^6

/-- Exact integer separating Hermitian matrix H_0 (diag(H_0) = 0) for U_3:
    H_0 = [[0, -3+4i, -10i], [-3-4i, 0, 9-4i], [10i, 9+4i, 0]].
    Verify H_0 is traceless Hermitian with zero diagonal. -/
def H0 (r c : Fin 3) : GInt :=
  match r.val, c.val with
  | 0, 1 => ⟨-3, 4⟩
  | 0, 2 => ⟨0, -10⟩
  | 1, 0 => ⟨-3, -4⟩
  | 1, 2 => ⟨9, -4⟩
  | 2, 0 => ⟨0, 10⟩
  | 2, 1 => ⟨9, 4⟩
  | _, _ => GInt.zero

/-! ## Section 8: Exact Gaussian Laguerre-Schur Cubic PSD Identity (Theorem 7) -/

end SteinhausLittlewood

end Airr_8JABWM


