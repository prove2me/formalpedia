-- Prove2me | Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
-- name    : ChiralCurvatureRectification_8BF9FQ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T09:45:33.832856+00:00
-- url     : https://prove2.me/theorems/ef5779bf-b244-5054-a2e3-61b69f343ba9
-- title:
--   Core Lean 4 Definitions for Chiral Curvature Rectification in N >= 3 Driven Quantum Markov Semigroups: Universal Hadamard-Adjoint Reduction, Sylvest
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Chiral Curvature Rectification in N >= 3 Driven Quantum Markov Semigroups: Universal Hadamard-Adjoint Reduction, Sylvester-Cartan Inertia Ceilings, Mittag-Leffler Exact Saturation, and Kernel-Certified Breaking of the Qubit Barrier** (`ARR-2026-3W5WK9QANW8BF9FQ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ChiralCurvatureRectification.lean` ([AIRR.SCIENCE record `ARR-2026-3W5WK9QANW8BF9FQ`](https://airr.science/papers/ARR-2026-3W5WK9QANW8BF9FQ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Chiral Curvature Rectification in N >= 3 Driven Quantum Markov Semigroups: Universal Hadamard-Adjoint Reduction, Sylvester-Cartan Inertia Ceilings, Mittag-Leffl", AIRR.SCIENCE record ARR-2026-3W5WK9QANW8BF9FQ, https://airr.science/papers/ARR-2026-3W5WK9QANW8BF9FQ/ — src/lean/ChiralCurvatureRectification.lean (definitions)

/-
  ChiralCurvatureRectification.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero native_decide, zero sorry).

  Formalizes the six core theorems on Chiral Curvature Rectification in N >= 3
  Weyl-Heisenberg Quantum Markov Semigroups:
    1. Eisenstein ring Z[omega] norm & universal Hadamard-Adjoint Hermitian reduction
       M_coh(gamma, H) = S(ln gamma) o ad_{iH} and exact N = 2 qubit cubic reduction.
    2. Universal Sylvester-Cartan inertia rectification ceiling R <= min(N^2-2, N^2 - sum m_k^2) <= N^2-N
       and rank-1 linear ceiling R <= 2(N-1).
    3. All-n Sylvester-Jacobi-Mittag-Leffler exact saturation theorem:
       det(lambda I - B_{r+1}) = h_{r+1}(lambda), parity h_{2k+1}(-lambda) = -h_{2k+1}(lambda),
       simple zero root h'_{2k+1}(0) = (2k)!, and exact Jacobi tridiagonal correspondence.
    4. Kernel-certified breaking of the qubit <= 2 barrier at N = 3 Weyl-Heisenberg chiral
       (R_3^WH >= 9236/3965 > 2) via exact commutator construction in Z[omega], Rayleigh quotient
       18472/305, and pure 2x2 Hermitian sum-of-squares positive-definiteness of M + 26 I_8,
       plus universal block embedding su(3) -> su(N) for all N >= 3.
    5. Exact hyperbolic-Vandermonde rigidity for monochromatic C_3 drives:
       (X^2 + Y^2 + W^2)^3 >= 54 X^2 Y^2 W^2 and sharp ceiling R_3^mono = (1 + sqrt 3) / 2.
    6. Cubic trace conservation law Re Tr((M + K)^3) = Tr(M^3) + 3 Tr(M K^2).

  Author: Lluis Eriksson (2026)
-/

namespace ChiralCurvatureRectification

/-! ## Section 1: Exact Eisenstein Integers Z[omega] (omega^2 + omega + 1 = 0) -/

/-- Element `a + b * omega` of `Z[omega]`, where `omega^2 + omega + 1 = 0`. -/
structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one  : ZOmega := ⟨1, 0⟩
def om   : ZOmega := ⟨0, 1⟩
def om2  : ZOmega := ⟨-1, -1⟩

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩
def mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩
def scale (s : Int) (x : ZOmega) : ZOmega := ⟨s * x.a, s * x.b⟩
/-- Complex conjugation in Z[omega]: `conj(a + b*omega) = (a - b) - b*omega`. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩
/-- Squared modulus in C: `|a + b*omega|^2 = a^2 - a*b + b^2`. -/
def normSq (x : ZOmega) : Int := x.a * x.a - x.a * x.b + x.b * x.b

instance : Zero ZOmega := ⟨zero⟩
instance : One ZOmega := ⟨one⟩
instance : Add ZOmega := ⟨add⟩
instance : Sub ZOmega := ⟨sub⟩
instance : Neg ZOmega := ⟨neg⟩
instance : Mul ZOmega := ⟨mul⟩

end ZOmega

/-! ## Section 2: Universal Hadamard-Adjoint Symmetry & Qubit Cubic Reduction -/

/-! ## Section 3: Universal Sylvester-Cartan Inertia Rectification Ceiling -/

/-- Sum of an integer list. -/
def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Count of strictly positive entries in an integer list. -/
def countPos : List Int → Nat
  | [] => 0
  | x :: xs => (if x > 0 then 1 else 0) + countPos xs

/-- Count of strictly negative entries in an integer list. -/
def countNeg : List Int → Nat
  | [] => 0
  | x :: xs => (if x < 0 then 1 else 0) + countNeg xs

/-- Sum of positive parts `max(x, 0)`. -/
def sumPos : List Int → Int
  | [] => 0
  | x :: xs => (if x > 0 then x else 0) + sumPos xs

/-- Sum of negative magnitudes `max(-x, 0)`. -/
def sumNegMag : List Int → Int
  | [] => 0
  | x :: xs => (if x < 0 then -x else 0) + sumNegMag xs

/-- Sum of natural numbers in a list. -/
def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

/-- Sum of squares of natural numbers in a list. -/
def natSumSq : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + natSumSq xs

/-! ## Section 4: Sylvester-Jacobi-Mittag-Leffler Exact Saturation Theorem (All k >= 1) -/

/-- Principal minors `q_n(lam)` of the upper-left `n x n` block of
    `B_{r+1} = diag(1, ..., 1, -r) + tridiag(1, 2, ..., r)`:
    `q_0(lam) = 1`, `q_1(lam) = lam - 1`, `q_{n+2}(lam) = (lam - 1) q_{n+1}(lam) + (n + 1)^2 q_n(lam)`. -/
def qPoly (lam : Int) : Nat → Int
  | 0 => 1
  | 1 => lam - 1
  | n + 2 => (lam - 1) * qPoly lam (n + 1) + ((n + 1 : Int) * (n + 1 : Int)) * qPoly lam n

/-- Mittag-Leffler polynomials `h_n(lam)`:
    `h_0(lam) = 1`, `h_1(lam) = lam`, `h_{n+2}(lam) = lam * h_{n+1}(lam) + (n + 1) * n * h_n(lam)`. -/
def hPoly (lam : Int) : Nat → Int
  | 0 => 1
  | 1 => lam
  | n + 2 => lam * hPoly lam (n + 1) + ((n + 1 : Int) * (n : Int)) * hPoly lam n

/-- Characteristic polynomial `det(lam I - B_{r+1})` expanded along the last row/column of
    `B_{r+1} = diag(1, ..., 1, -r) + tridiag(1, 2, ..., r)` for any `r >= 1`. -/
def charPolyB (lam : Int) (r : Nat) : Int :=
  match r with
  | 0 => lam
  | k + 1 => (lam + (k + 1 : Int)) * qPoly lam (k + 1) +
      ((k + 1 : Int) * (k + 1 : Int)) * qPoly lam k

/-- Factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Formal derivative `h'_n(0)` computed from the Mittag-Leffler recurrence
    `h'_{n+2}(0) = h_{n+1}(0) + (n + 1) * n * h'_n(0)`. -/
def hDeriv0 : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => hPoly 0 (n + 1) + ((n + 1 : Int) * (n : Int)) * hDeriv0 n

/-- Characteristic polynomial `jPoly x n = det(x I_n - J_n)` of the irreducible Hermitian
    Jacobi tridiagonal matrix `J_n` with zero diagonal and squared subdiagonals
    `b_j^2 = (j + 1) * j` (`j >= 1`), corresponding to `A_{2k}^Jacobi` via `x = -i * lam` (`x^2 = -lam^2`). -/
def jPoly (x : Int) : Nat → Int
  | 0 => 1
  | 1 => x
  | n + 2 => x * jPoly x (n + 1) - ((n + 2 : Int) * (n + 1 : Int)) * jPoly x n

/-! ## Section 5: Hyperbolic-Vandermonde Rigidity for Monochromatic C_3 Drives -/

/-! ## Section 6: Cubic Trace Conservation Law (Theorem 6) -/

/-- Matrix subtraction over `Z[omega]`. -/
def matSub {n : Nat} (A B : Fin n → Fin n → ZOmega) : Fin n → Fin n → ZOmega :=
  fun i j => ZOmega.sub (A i j) (B i j)

def matH {n : Nat} (A : Fin n → Fin n → ZOmega) : Fin n → Fin n → ZOmega :=
  fun i j => ZOmega.conj (A j i)

/-- `2 * Re(a + b * omega) = 2a - b` in `Z[omega]`, since `Re(omega) = -1/2`. -/
def twoRe (z : ZOmega) : Int := 2 * z.a - z.b

/-! ## Section 7: Kernel-Certified Breaking of the Qubit <= 2 Barrier at N = 3 (and All N >= 3) -/

/-- Unrolled sums over `Fin 3` and `Fin 8` for instant kernel reduction (zero `native_decide`). -/
def sum3 (f : Fin 3 → ZOmega) : ZOmega :=
  ZOmega.add (ZOmega.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩)) (f ⟨2, by omega⟩)

def sum8 (f : Fin 8 → ZOmega) : ZOmega :=
  ZOmega.add
    (ZOmega.add (ZOmega.add (f ⟨0, by omega⟩) (f ⟨1, by omega⟩))
                (ZOmega.add (f ⟨2, by omega⟩) (f ⟨3, by omega⟩)))
    (ZOmega.add (ZOmega.add (f ⟨4, by omega⟩) (f ⟨5, by omega⟩))
                (ZOmega.add (f ⟨6, by omega⟩) (f ⟨7, by omega⟩)))

def matMul3 (A B : Fin 3 → Fin 3 → ZOmega) : Fin 3 → Fin 3 → ZOmega :=
  fun i j => sum3 (fun k => ZOmega.mul (A i k) (B k j))

def matTr3 (A : Fin 3 → Fin 3 → ZOmega) : ZOmega :=
  sum3 (fun i => A i i)

/-- Exact 3x3 Weyl-Heisenberg shift `X` and clock `Z` matrices over `Z[omega]`. -/
def whX : Fin 3 → Fin 3 → ZOmega
  | ⟨0, _⟩, ⟨2, _⟩ => ZOmega.one
  | ⟨1, _⟩, ⟨0, _⟩ => ZOmega.one
  | ⟨2, _⟩, ⟨1, _⟩ => ZOmega.one
  | _, _           => ZOmega.zero

def whZ : Fin 3 → Fin 3 → ZOmega
  | ⟨0, _⟩, ⟨0, _⟩ => ZOmega.one
  | ⟨1, _⟩, ⟨1, _⟩ => ZOmega.om
  | ⟨2, _⟩, ⟨2, _⟩ => ZOmega.om2
  | _, _           => ZOmega.zero

def matId3 : Fin 3 → Fin 3 → ZOmega :=
  fun i j => if i = j then ZOmega.one else ZOmega.zero

def matPow3 (A : Fin 3 → Fin 3 → ZOmega) : Nat → (Fin 3 → Fin 3 → ZOmega)
  | 0 => matId3
  | n + 1 => matMul3 (matPow3 A n) A

/-- The 8 non-identity Weyl-Heisenberg operators `W_{a,b} = X^a Z^b` in lexicographic order
    `(0,1), (0,2), (1,0), (1,1), (1,2), (2,0), (2,1), (2,2)`. -/
def whKey : Fin 8 → Nat × Nat
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 0)
  | ⟨3, _⟩ => (1, 1)
  | ⟨4, _⟩ => (1, 2)
  | ⟨5, _⟩ => (2, 0)
  | ⟨6, _⟩ => (2, 1)
  | ⟨7, _⟩ => (2, 2)

def whBasis (idx : Fin 8) : Fin 3 → Fin 3 → ZOmega :=
  let (a, b) := whKey idx
  matMul3 (matPow3 whX a) (matPow3 whZ b)

/-- Four pair-representative indices `(0,1), (1,0), (1,1), (1,2)` generating the 8 pure `Z[omega]`
    skew-Hermitian basis elements `A_p = (2*omega + 1)(W_p + W_p*)` and `B_p = W_p - W_p*`. -/
def su3Gen (d : Fin 8) : Fin 3 → Fin 3 → ZOmega :=
  let repIdx : Fin 8 := match d.val / 2 with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨2, by omega⟩
    | 2 => ⟨3, by omega⟩
    | _ => ⟨4, by omega⟩
  let W := whBasis repIdx
  let WH := matH W
  if d.val % 2 = 0 then
    fun i j => ZOmega.mul ⟨1, 2⟩ (ZOmega.add (W i j) (WH i j))
  else
    matSub W WH

/-- Exact integer Hamiltonian coefficients `cv = [-7, -1, -2, 0, -1, 2, 3, 8]`. -/
def cvWitness : Fin 8 → Int
  | ⟨0, _⟩ => -7
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => -2
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 8

/-- Exact positive rate square-roots `sq = [1, 4, 2, 4, 3, 5, 8, 3]`
    so `gamma_a = sq(a)^2 in {1, 16, 4, 16, 9, 25, 64, 9}`. -/
def sqWitness : Fin 8 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 5
  | ⟨6, _⟩ => 8
  | ⟨7, _⟩ => 3

/-- Skew-Hermitian operator `iH_witness = sum_{d=0}^7 cv[d] * su3Gen[d]` in `Z[omega]^{3x3}`. -/
def iHWitness : Fin 3 → Fin 3 → ZOmega :=
  fun i j => sum8 (fun d => ZOmega.scale (cvWitness d) (su3Gen d i j))

/-- Explicit reduced 3x3 table of `iHWitness` (proved equal to `iHWitness` below). -/
def iHWitnessFast : Fin 3 → Fin 3 → ZOmega
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨-14, -28⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨-10, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-11, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨10, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨6, 12⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨-7, -12⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨11, 0⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨-5, -12⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨8, 16⟩

/-- Exact adjoint matrix entry `3 * alpha_{a,c} = Tr(W_c* [iH, W_a])` in `Z[omega]`. -/
def threeAlphaWitness (a c : Fin 8) : ZOmega :=
  let Wa := whBasis a
  let WcH := matH (whBasis c)
  let comm := matSub (matMul3 iHWitness Wa) (matMul3 Wa iHWitness)
  matTr3 (matMul3 WcH comm)

def threeAlphaFast (a c : Fin 8) : ZOmega :=
  let Wa := whBasis a
  let WcH := matH (whBasis c)
  let comm := matSub (matMul3 iHWitnessFast Wa) (matMul3 Wa iHWitnessFast)
  matTr3 (matMul3 WcH comm)

/-- Direct pattern-matching matrix `M_int = 120 * M_coh(gamma, H)` over `Z[omega]^{8x8}`. -/
def mInt : Fin 8 → Fin 8 → ZOmega
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨0, _⟩, ⟨2, _⟩ => ⟨-1530, -90⟩
  | ⟨0, _⟩, ⟨3, _⟩ => ⟨1350, 1350⟩
  | ⟨0, _⟩, ⟨4, _⟩ => ⟨160, 800⟩
  | ⟨0, _⟩, ⟨5, _⟩ => ⟨-1440, -288⟩
  | ⟨0, _⟩, ⟨6, _⟩ => ⟨0, 2835⟩
  | ⟨0, _⟩, ⟨7, _⟩ => ⟨-2720, -2560⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨2, _⟩ => ⟨360, -90⟩
  | ⟨1, _⟩, ⟨3, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩, ⟨4, _⟩ => ⟨0, -210⟩
  | ⟨1, _⟩, ⟨5, _⟩ => ⟨-432, 27⟩
  | ⟨1, _⟩, ⟨6, _⟩ => ⟨-90, 360⟩
  | ⟨1, _⟩, ⟨7, _⟩ => ⟨-210, -210⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨-1440, 90⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨450, 90⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨3, _⟩ => ⟨-1980, -1800⟩
  | ⟨2, _⟩, ⟨4, _⟩ => ⟨100, -1000⟩
  | ⟨2, _⟩, ⟨5, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩, ⟨6, _⟩ => ⟨-225, -1125⟩
  | ⟨2, _⟩, ⟨7, _⟩ => ⟨800, 850⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, -1350⟩
  | ⟨3, _⟩, ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨-180, 1800⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨0, 0⟩
  | ⟨3, _⟩, ⟨4, _⟩ => ⟨770, 700⟩
  | ⟨3, _⟩, ⟨5, _⟩ => ⟨-27, 432⟩
  | ⟨3, _⟩, ⟨6, _⟩ => ⟨540, 540⟩
  | ⟨3, _⟩, ⟨7, _⟩ => ⟨0, 0⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨-640, -800⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨210, 210⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨1100, 1000⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨70, -700⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨0, 0⟩
  | ⟨4, _⟩, ⟨5, _⟩ => ⟨-320, -256⟩
  | ⟨4, _⟩, ⟨6, _⟩ => ⟨0, 0⟩
  | ⟨4, _⟩, ⟨7, _⟩ => ⟨0, 0⟩
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨-1152, 288⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨-459, -27⟩
  | ⟨5, _⟩, ⟨2, _⟩ => ⟨0, 0⟩
  | ⟨5, _⟩, ⟨3, _⟩ => ⟨-459, -432⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨-64, 256⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨0, 0⟩
  | ⟨5, _⟩, ⟨6, _⟩ => ⟨-117, -1287⟩
  | ⟨5, _⟩, ⟨7, _⟩ => ⟨1280, 1408⟩
  | ⟨6, _⟩, ⟨0, _⟩ => ⟨-2835, -2835⟩
  | ⟨6, _⟩, ⟨1, _⟩ => ⟨-450, -360⟩
  | ⟨6, _⟩, ⟨2, _⟩ => ⟨900, 1125⟩
  | ⟨6, _⟩, ⟨3, _⟩ => ⟨0, -540⟩
  | ⟨6, _⟩, ⟨4, _⟩ => ⟨0, 0⟩
  | ⟨6, _⟩, ⟨5, _⟩ => ⟨1170, 1287⟩
  | ⟨6, _⟩, ⟨6, _⟩ => ⟨0, 0⟩
  | ⟨6, _⟩, ⟨7, _⟩ => ⟨275, 3025⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨-160, 2560⟩
  | ⟨7, _⟩, ⟨1, _⟩ => ⟨0, 210⟩
  | ⟨7, _⟩, ⟨2, _⟩ => ⟨-50, -850⟩
  | ⟨7, _⟩, ⟨3, _⟩ => ⟨0, 0⟩
  | ⟨7, _⟩, ⟨4, _⟩ => ⟨0, 0⟩
  | ⟨7, _⟩, ⟨5, _⟩ => ⟨-128, -1408⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨-2750, -3025⟩
  | ⟨7, _⟩, ⟨7, _⟩ => ⟨0, 0⟩

/-- Small integer Rayleigh witness vector `v in Z[omega]^8`. -/
def vRayleigh : Fin 8 → ZOmega
  | ⟨0, _⟩ => ⟨4, 0⟩
  | ⟨1, _⟩ => ⟨0, 0⟩
  | ⟨2, _⟩ => ⟨-2, 0⟩
  | ⟨3, _⟩ => ⟨0, -2⟩
  | ⟨4, _⟩ => ⟨-1, -1⟩
  | ⟨5, _⟩ => ⟨-2, 0⟩
  | ⟨6, _⟩ => ⟨-4, -4⟩
  | ⟨7, _⟩ => ⟨0, 4⟩

/-- Exact squared Euclidean norm `||v||^2` of `v : Fin 8 -> ZOmega`. -/
def vecNormSq8 (v : Fin 8 → ZOmega) : Int :=
  ZOmega.normSq (v ⟨0, by omega⟩) + ZOmega.normSq (v ⟨1, by omega⟩) +
  ZOmega.normSq (v ⟨2, by omega⟩) + ZOmega.normSq (v ⟨3, by omega⟩) +
  ZOmega.normSq (v ⟨4, by omega⟩) + ZOmega.normSq (v ⟨5, by omega⟩) +
  ZOmega.normSq (v ⟨6, by omega⟩) + ZOmega.normSq (v ⟨7, by omega⟩)

/-- Exact Hermitian quadratic form `<v, A v>` in `Z[omega]`. -/
def quadForm8 (A : Fin 8 → Fin 8 → ZOmega) (v : Fin 8 → ZOmega) : ZOmega :=
  sum8 (fun i => sum8 (fun j => ZOmega.mul (ZOmega.conj (v i)) (ZOmega.mul (A i j) (v j))))

/-- Direct pattern-matching lower-triangular Cholesky factor `C_int` (`sc = 192`, `max|C_int| = 976`)
    for `M_sym + 26 I_8`. -/
def cInt : Fin 8 → Fin 8 → ZOmega
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨976, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨976, 0⟩
  | ⟨2, _⟩, ⟨0, _⟩ => ⟨-453, 28⟩
  | ⟨2, _⟩, ⟨1, _⟩ => ⟨141, 28⟩
  | ⟨2, _⟩, ⟨2, _⟩ => ⟨847, 0⟩
  | ⟨3, _⟩, ⟨0, _⟩ => ⟨0, -425⟩
  | ⟨3, _⟩, ⟨2, _⟩ => ⟨-51, 426⟩
  | ⟨3, _⟩, ⟨3, _⟩ => ⟨753, 0⟩
  | ⟨4, _⟩, ⟨0, _⟩ => ⟨-202, -252⟩
  | ⟨4, _⟩, ⟨1, _⟩ => ⟨66, 66⟩
  | ⟨4, _⟩, ⟨2, _⟩ => ⟨282, 212⟩
  | ⟨4, _⟩, ⟨3, _⟩ => ⟨59, 2⟩
  | ⟨4, _⟩, ⟨4, _⟩ => ⟨910, 0⟩
  | ⟨5, _⟩, ⟨0, _⟩ => ⟨-362, 91⟩
  | ⟨5, _⟩, ⟨1, _⟩ => ⟨-144, -8⟩
  | ⟨5, _⟩, ⟨2, _⟩ => ⟨-189, 33⟩
  | ⟨5, _⟩, ⟨3, _⟩ => ⟨-70, -77⟩
  | ⟨5, _⟩, ⟨4, _⟩ => ⟨35, 147⟩
  | ⟨5, _⟩, ⟨5, _⟩ => ⟨834, 0⟩
  | ⟨6, _⟩, ⟨0, _⟩ => ⟨-892, -892⟩
  | ⟨6, _⟩, ⟨1, _⟩ => ⟨-141, -113⟩
  | ⟨6, _⟩, ⟨2, _⟩ => ⟨-128, -85⟩
  | ⟨6, _⟩, ⟨3, _⟩ => ⟨-33, 205⟩
  | ⟨6, _⟩, ⟨4, _⟩ => ⟨-158, 30⟩
  | ⟨6, _⟩, ⟨5, _⟩ => ⟨-19, -62⟩
  | ⟨6, _⟩, ⟨6, _⟩ => ⟨211, 0⟩
  | ⟨7, _⟩, ⟨0, _⟩ => ⟨-51, 805⟩
  | ⟨7, _⟩, ⟨1, _⟩ => ⟨0, 66⟩
  | ⟨7, _⟩, ⟨2, _⟩ => ⟨-76, 110⟩
  | ⟨7, _⟩, ⟨3, _⟩ => ⟨373, -7⟩
  | ⟨7, _⟩, ⟨4, _⟩ => ⟨178, 137⟩
  | ⟨7, _⟩, ⟨5, _⟩ => ⟨-190, -150⟩
  | ⟨7, _⟩, ⟨6, _⟩ => ⟨25, -114⟩
  | ⟨7, _⟩, ⟨7, _⟩ => ⟨130, 0⟩
  | _, _           => ZOmega.zero

/-- Exact integer residual `R = 192^2 * (M_int + 3120 * I_8) - 120 * (C_int * C_int^*)`
    in `Z[omega]^{8x8}`, where `3120 = 120 * 26`. -/
def rCert (i j : Fin 8) : ZOmega :=
  let cc := sum8 (fun k => ZOmega.mul (cInt i k) (ZOmega.conj (cInt j k)))
  let aij := if i = j then ZOmega.add (mInt i j) ⟨3120, 0⟩ else mInt i j
  ZOmega.sub (ZOmega.scale (192 * 192) aij) (ZOmega.scale 120 cc)

/-! ## Section 8: Universal Block Embedding su(3) -> su(N) for ALL N >= 3 -/

end ChiralCurvatureRectification


