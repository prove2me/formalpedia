-- Prove2me | Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
-- name    : StrongBMVStabilitySharp_8ZYRMA
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T06:38:14.825525+00:00
-- url     : https://prove2.me/theorems/a66ec3c5-1a07-54d9-88db-a2ab8e9115b9
-- title:
--   Core Lean 4 Definitions for Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability** (`ARR-2026-33E6B3RX2W8ZYRMA`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/StrongBMVStabilitySharp.lean` ([AIRR.SCIENCE record `ARR-2026-33E6B3RX2W8ZYRMA`](https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy, Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability", AIRR.SCIENCE record ARR-2026-33E6B3RX2W8ZYRMA, https://airr.science/papers/ARR-2026-33E6B3RX2W8ZYRMA/ (DOI: 10.5281/zenodo.24731813) — lean/StrongBMVStabilitySharp.lean (definitions)

/-
  StrongBMVStabilitySharp.lean
  Standalone zero-import Lean 4.36.0 formalization (v2) for ARR-2026-33E6B3RX2W8ZYRMA:
  "Quantitative Strong-BMV Commutator Stability, Sharp Indefinite Parity Dichotomy,
   Exact Phase-Boundary Monotonicity, and All-m Higher-Order l = 2 Stability"

  Formalizes actual 2x2 and n x n real matrices, exact Hurwitz word sums S_{m,1} and S_{m,2},
  commutator Frobenius norms, and algebraic proofs for all four main theorems:
    (1) Single-m PSD commutator stability for ALL m >= 2:
          ||[A, B]||_F^2 <= (6 / (m^2 - 1)) * ||A||_op^2 * ((Tr B)^2 - sum_i B_{ii}^2),
        exact m = 2 golden-ratio Z[sqrt(5)] factorization, COMPLETE 2-parameter equality
        family B = [[b1, sqrt(eta_* b1 b2)], [sqrt(eta_* b1 b2), b2]] (b1, b2 > 0), exact
        n >= 3 zero-padded equality B_2 oplus 0_{n-2}, equal-diagonal rigidity ONLY for
        the weaker (1 - 1/n)(Tr B)^2 bound, and Remark 2.3 counterexample against Tr(B^2).
    (2) Sharp indefinite self-adjoint parity dichotomy:
        n x n matrix-level single-even-m annihilation of H_- and all cross-terms + exact
        principal compression S_{m,1}(A, B) = S_{m,1}(A_+, B); exact algebraic cancellation
        for strict odd-m monotonicity; and normalized odd-m witness inequalities.
    (3) Strict all-m phase-boundary monotonicity eta_m(rho) > eta_{m+1}(rho) via positive-
        coefficient second-difference factorization.
    (4) Higher-order l = 2: inductive 2x2 matrix word-sum closed form for S_{m,2}(A, B) for
        ALL m >= 2 and arbitrary b1, b2, b12; complete positive-coefficient decomposition
        D_m = A_m + B_m + rev(A_m) proving strict rank-1 negativity for ALL b1, b2 > 0 and
        ALL m >= 3; and the triangular-variance identity + AM-GM denominator certifying the
        unconditional 2x2 single-m O(1/m) commutator stability bound for S_{m,2}(A, B) >= 0.

  Axiom discipline: zero imports, zero sorry, zero warnings (-DwarningAsError=true),
  zero custom axioms, zero Classical.choice.
-/

namespace StrongBMVStabilitySharp

-- ============================================================================
-- Section 0: Concrete 2x2 and n x n Matrix Algebra + Z[sqrt(5)] Arithmetic
-- ============================================================================

structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving DecidableEq

def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.diag (x y : Int) : Mat2 := ⟨x, 0, 0, y⟩
def Mat2.sym (b1 b12 b2 : Int) : Mat2 := ⟨b1, b12, b12, b2⟩

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a11 + Y.a11, X.a12 + Y.a12, X.a21 + Y.a21, X.a22 + Y.a22⟩

def Mat2.sub (X Y : Mat2) : Mat2 :=
  ⟨X.a11 - Y.a11, X.a12 - Y.a12, X.a21 - Y.a21, X.a22 - Y.a22⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a11 * Y.a11 + X.a12 * Y.a21,
   X.a11 * Y.a12 + X.a12 * Y.a22,
   X.a21 * Y.a11 + X.a22 * Y.a21,
   X.a21 * Y.a12 + X.a22 * Y.a22⟩

def Mat2.pow (X : Mat2) : Nat → Mat2
  | 0 => Mat2.one
  | k + 1 => Mat2.mul (Mat2.pow X k) X

def Mat2.comm (A B : Mat2) : Mat2 :=
  Mat2.sub (Mat2.mul A B) (Mat2.mul B A)

def Mat2.frobSq (X : Mat2) : Int :=
  X.a11 * X.a11 + X.a12 * X.a12 + X.a21 * X.a21 + X.a22 * X.a22

def Mat2.tr (X : Mat2) : Int := X.a11 + X.a22
def Mat2.diagSq (X : Mat2) : Int := X.a11 * X.a11 + X.a22 * X.a22

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def sumMat2 : Nat → (Nat → Mat2) → Mat2
  | 0, _ => Mat2.zero
  | n + 1, f => Mat2.add (sumMat2 n f) (f n)

/-- First Hurwitz product S_{m, 1}(A, B) = sum_{j=0}^{m-1} A^j B A^{m-1-j} for 2x2 matrices. -/
def S1_mat2 (m : Nat) (A B : Mat2) : Mat2 :=
  sumMat2 m (fun j => Mat2.mul (Mat2.mul (Mat2.pow A j) B) (Mat2.pow A (m - 1 - j)))

/-- Second Hurwitz product S_{m, 2}(A, B) = sum_{i+j+k = m-2} A^i B A^j B A^k for 2x2 matrices. -/
def S2_mat2 (m : Nat) (A B : Mat2) : Mat2 :=
  if m < 2 then Mat2.zero
  else
    let d := m - 2
    sumMat2 (d + 1) (fun i =>
      sumMat2 (d - i + 1) (fun j =>
        let k := d - i - j
        Mat2.mul (Mat2.mul (Mat2.mul (Mat2.mul (Mat2.pow A i) B) (Mat2.pow A j)) B) (Mat2.pow A k)))

/-- Divided-difference polynomial psi_m(x, y) = sum_{j=0}^{m-1} x^j y^{m-1-j}. -/
def psiM (m : Nat) (x y : Int) : Int :=
  sumInt m (fun j => (x ^ j) * (y ^ (m - 1 - j)))

/-- Exact Z[sqrt(5)] ring element u + v*sqrt(5). -/
structure Z5 where
  re : Int
  im : Int
  deriving DecidableEq

def Z5.ofInt (n : Int) : Z5 := ⟨n, 0⟩
def Z5.add (x y : Z5) : Z5 := ⟨x.re + y.re, x.im + y.im⟩
def Z5.sub (x y : Z5) : Z5 := ⟨x.re - y.re, x.im - y.im⟩
def Z5.mul (x y : Z5) : Z5 := ⟨x.re * y.re + 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩

/-- Exact n x n matrix over Int. -/
abbrev Mat (n : Nat) := Fin n → Fin n → Int

/-- Entrywise first Hurwitz product S_{m, 1}(diag(lam), B)_{i, j} = psi_m(lam_i, lam_j) * B_{i, j}. -/
def S1_diag_entry {n : Nat} (m : Nat) (lam : Fin n → Int) (B : Mat n) : Mat n :=
  fun i j => psiM m (lam i) (lam j) * B i j

/-- Entrywise commutator [diag(lam), B]_{i, j} = (lam_i - lam_j) * B_{i, j}. -/
def comm_diag_entry {n : Nat} (lam : Fin n → Int) (B : Mat n) : Mat n :=
  fun i j => (lam i - lam j) * B i j

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def matFrobSq {n : Nat} (M : Mat n) : Int :=
  sumFin n (fun i => sumFin n (fun j => M i j * M i j))

def matTr {n : Nat} (M : Mat n) : Int :=
  sumFin n (fun i => M i i)

def matDiagSq {n : Nat} (M : Mat n) : Int :=
  sumFin n (fun i => M i i * M i i)

/-- Zero-padding of a 2x2 matrix into an n x n matrix (B_2 oplus 0_{n-2}). -/
def zeroPad2 (n : Nat) (B2 : Mat2) : Mat n :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => B2.a11
    | 0, 1 => B2.a12
    | 1, 0 => B2.a21
    | 1, 1 => B2.a22
    | _, _ => 0

-- Private helper lemmas for finite sums and matrix powers

-- ============================================================================
-- Section 1: Single-m PSD Stability, Matrix Word-Sum Formula, and
--            Complete m = 2 Golden-Ratio Equality Manifold (Theorem 2.1)
-- ============================================================================

def pairedSumSq : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 2 => (m + 1) * (m + 1) + pairedSumSq m

-- ============================================================================
-- Section 2: Sharp Indefinite Self-Adjoint Parity Dichotomy (Theorem 3.1)
-- ============================================================================

-- ============================================================================
-- Section 3: Exact Phase-Boundary Monotonicity (Theorem 4.1)
-- ============================================================================

-- ============================================================================
-- Section 4: Higher-Order l = 2: Inductive Matrix Closed Form, General Rank-1
--            A_m / B_m / D_m Decomposition, and 2x2 Single-m Stability (Thm 5.1)
-- ============================================================================

/-- P_m(r) = sum_{j=0}^{m-2} (m - 1 - j) * r^j. -/
def polyP (m : Nat) (r : Int) : Int :=
  if m < 2 then 0
  else sumInt (m - 1) (fun j => ((m - 1 - j : Nat) : Int) * (r ^ j))

/-- Q_m(r) = sum_{j=0}^{m-2} (j + 1) * r^j. -/
def polyQ (m : Nat) (r : Int) : Int :=
  if m < 2 then 0
  else sumInt (m - 1) (fun j => ((j + 1 : Nat) : Int) * (r ^ j))

/-- Triangular number M_m = m(m - 1)/2 = sum_{i=0}^{m-2} (m - 1 - i). -/
def triM (m : Nat) : Int :=
  sumInt (m - 1) (fun i => ((m - 1 - i : Nat) : Int))

/-- Cleared numerators 120 * a_{m,k}, 120 * b_{m,k}, 120 * binom(k+5, 5), and 120 * d_{m,k}. -/
def aNum (m k : Int) : Int :=
  (k + 1) * (k + 2) * (k + 3) * (k * k - 10 * k * m + 9 * k + 10 * (m * m) - 30 * m + 20)

def bNum (m k : Int) : Int :=
  (k + 1) * (k + 2) * (k + 3) * (k + 4) * (5 * m - 5 - k)

def binom5Num (k : Int) : Int :=
  (k + 1) * (k + 2) * (k + 3) * (k + 4) * (k + 5)

def dNum (m k : Int) : Int :=
  (k + 1) * (k + 2) * (k + 3) * (k * k - 5 * k * m + 9 * k + 10 * (m * m) - 10 * m + 20)

/-- Triangular distribution moments S_0 = triM, S_1 = triS1, S_2 = triS2 for l = 2 stability variance. -/
def triS1 (m : Nat) : Int :=
  sumInt (m - 1) (fun i => ((m - 1 - i : Nat) : Int) * (i : Int))

def triS2 (m : Nat) : Int :=
  sumInt (m - 1) (fun i => ((m - 1 - i : Nat) : Int) * ((i : Int) * (i : Int)))

end StrongBMVStabilitySharp


