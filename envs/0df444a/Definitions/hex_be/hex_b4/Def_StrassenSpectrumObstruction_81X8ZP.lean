-- Prove2me | Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP
-- name    : StrassenSpectrumObstruction_81X8ZP
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T19:38:16.285251+00:00
-- url     : https://prove2.me/theorems/beb4d26e-0dce-5192-9247-f142bb5abee1
-- title:
--   Core Lean 4 Definitions for Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Str
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation** (`ARR-2026-3777A0KH3T81X8ZP`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/StrassenSpectrumObstruction.lean` ([AIRR.SCIENCE record `ARR-2026-3777A0KH3T81X8ZP`](https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Superadditivity Obstructions, Unbounded Non-Crossing Bipartition Failure, and Decomposable-Semiring Mechanization of Strassen Asymptotic Spectrum Interpolation", AIRR.SCIENCE record ARR-2026-3777A0KH3T81X8ZP, https://airr.science/papers/ARR-2026-3777A0KH3T81X8ZP/ (DOI: 10.5281/zenodo.24653429) — lean/StrassenSpectrumObstruction.lean (definitions)

/-
  StrassenSpectrumObstruction.lean
  Standalone zero-import Lean 4.36.0 mechanization for ARR-2026-3777A0KH3T81X8ZP v2:
    1. Abstract Strassen preordered semirings, spectral points (monotone semiring homomorphisms),
       A-decompositions, subadditivity & submultiplicativity of A-length, and Vrana-Zuiddam
       regularized functional dominance bounds (Theorem 2.1).
    2. Real finite matrices over arbitrary commutative rings, block-diagonal direct sum rank
       subadditivity, and Kronecker product rank submultiplicativity (Theorem 2.2).
    3. Exact root-free algebraic superadditivity obstruction & unbounded divergence of naive
       flattening-rank geometric means:
         - Exact identity ((a1+a2)(b1+b2) - a1 b1 - a2 b2)^2 - 4 a1 b1 a2 b2 = (a1 b2 - a2 b1)^2
         - Exact cubic divergence (2m + 1)^3 - 27 m^2 = (m - 1)^2 (8m + 1) >= 0 (equality iff m = 1)
         - Explicit repair of v1's counterexamples (<1,2,1>(+)<1,1,2> and W3(+)<1,2,3>)
    4. All-r, all-rational-t in (0, 1), all-k >= 5 B-goodness failure for non-crossing bipartitions
       via the exact factorization (d + 1) - d^t - d^{1-t} = (d^t - 1)(d^{1-t} - 1) > 0 and
       unbounded midpoint violation ratio (Theorem 4.2).
    5. W_3 Z[eps] border-rank-2 polynomial witness, exponential separation 27^k < 32^k, and
       12-digit exact rational bracket on p(t) = 8t^3 - 4t^2 - 4t + 1 for C_7 (Theorem 5.1).
  Constraints: zero external imports, zero sorry, zero warnings, zero custom axioms
               (11/12 public theorems avoid Classical.choice; mat_rank_kron_le uses standard Lean 4 core axioms).
-/

set_option autoImplicit false

namespace StrassenSpectrumObstruction

/-! ### 0. Tiny Constructive Zero-Axiom Integer Ring Helper -/

/-! ### 1. Abstract Strassen Preordered Semirings & A-Decomposable Semirings -/

/-- A Strassen preordered commutative semiring `(S, 0, 1, +, *, ≤)`. -/
structure StrassenSemiring (S : Type) where
  zero : S
  one : S
  add : S → S → S
  mul : S → S → S
  le : S → S → Prop
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  zero_mul : ∀ x, mul zero x = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_le_add : ∀ x1 x2 y1 y2, le x1 x2 → le y1 y2 → le (add x1 y1) (add x2 y2)
  mul_le_mul : ∀ x1 x2 y1 y2, le x1 x2 → le y1 y2 → le (mul x1 y1) (mul x2 y2)

/-- Sum of a finite list in a Strassen semiring. -/
def listSum {S : Type} (R : StrassenSemiring S) : List S → S
  | [] => R.zero
  | a :: xs => R.add a (listSum R xs)

/-- Pairwise product list `xs × ys` of two lists in `S`. -/
def listProd {S : Type} (R : StrassenSemiring S) : List S → List S → List S
  | [], _ => []
  | x :: xs, ys => (ys.map (R.mul x)) ++ listProd R xs ys

/-- An `A`-decomposition of `s` (Vrana-Zuiddam Section 2.1). -/
structure ADecomp {S : Type} (R : StrassenSemiring S) (A : S → Prop) (s : S) where
  elems : List S
  mem_A : ∀ a, a ∈ elems → A a
  each_le : ∀ a, a ∈ elems → R.le a s
  sum_ge : R.le s (listSum R elems)

/-- Power `s^n` in a Strassen semiring. -/
def semiringPow {S : Type} (R : StrassenSemiring S) (s : S) : Nat → S
  | 0 => R.one
  | k + 1 => R.mul s (semiringPow R s k)

/-- Integer-valued monotone semiring homomorphism (spectral point in `Δ(S)`). -/
structure IntSpectralPoint {S : Type} (R : StrassenSemiring S) where
  eval : S → Int
  eval_zero : eval R.zero = 0
  eval_one : eval R.one = 1
  eval_add : ∀ x y, eval (R.add x y) = eval x + eval y
  eval_mul : ∀ x y, eval (R.mul x y) = eval x * eval y
  eval_mono : ∀ x y, R.le x y → eval x ≤ eval y

/-! ### 2. Real Finite Matrices over Arbitrary Rings: Direct Sum & Kronecker Rank Bounds -/

/-- Commutative ring interface for finite-matrix rank factorizations. -/
structure CommRingOps (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  zero_mul : ∀ x, mul zero x = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

def ringSum {K : Type} (R : CommRingOps K) : (n : Nat) → (Fin n → K) → K
  | 0, _ => R.zero
  | k + 1, f => R.add (ringSum R k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

theorem div_lt_of_lt_mul_right {x a b : Nat} (h : x < a * b) : x / b < a := by
  have h' : x < b * a := by rw [Nat.mul_comm]; exact h
  exact Nat.div_lt_of_lt_mul h'

/-- Finite `m × n` matrix over `K`. -/
abbrev Mat (K : Type) (m n : Nat) := Fin m → Fin n → K

/-- Matrix multiplication `U * V` (`m × r` times `r × n`). -/
def matMul {K : Type} (R : CommRingOps K) {m r n : Nat} (U : Mat K m r) (V : Mat K r n) : Mat K m n :=
  fun i j => ringSum R r (fun t => R.mul (U i t) (V t j))

/-- Factorization witness `rk(M) ≤ r`: `M = U * V` with inner dimension `r`. -/
def HasRankLe {K : Type} (R : CommRingOps K) {m n : Nat} (M : Mat K m n) (r : Nat) : Prop :=
  ∃ (U : Mat K m r) (V : Mat K r n), ∀ i j, M i j = matMul R U V i j

/-- Block-diagonal direct sum `A ⊕ B` of matrices `m1 × n1` and `m2 × n2`. -/
def matDirectSum {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2) : Mat K (m1 + m2) (n1 + n2) :=
  fun i j =>
    if hi : i.val < m1 then
      if hj : j.val < n1 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else R.zero
    else
      if hj : j.val < n1 then R.zero else B ⟨i.val - m1, by omega⟩ ⟨j.val - n1, by omega⟩

/-- Kronecker product `A ⊗ B` of matrices `m1 × n1` and `m2 × n2`. -/
def matKron {K : Type} (R : CommRingOps K) {m1 n1 m2 n2 : Nat}
    (A : Mat K m1 n1) (B : Mat K m2 n2) : Mat K (m1 * m2) (n1 * n2) :=
  fun i j =>
    if hm2 : m2 = 0 then R.zero
    else if hn2 : n2 = 0 then R.zero
    else
      R.mul (A ⟨i.val / m2, div_lt_of_lt_mul_right i.isLt⟩
               ⟨j.val / n2, div_lt_of_lt_mul_right j.isLt⟩)
            (B ⟨i.val % m2, Nat.mod_lt _ (Nat.pos_of_ne_zero hm2)⟩
               ⟨j.val % n2, Nat.mod_lt _ (Nat.pos_of_ne_zero hn2)⟩)

/-! ### 3. Theorem 3.1: Exact Superadditivity Obstruction & Unbounded Divergence -/

/-! ### 4. Theorem 4.2: All-r, All-t in (0, 1), All-k >= 5 B-Goodness Failure -/

/-! ### 5. Theorem 5.1: W_3 Border-Rank-2 Cube Separation & 12-Digit Exact Rational C_7 Bracket -/

/-- Cleared-denominator cubic `P(a, b) = 8a^3 - 4a^2 b - 4a b^2 + b^3`. -/
def cheb7Num (a b : Int) : Int :=
  8 * a ^ 3 - 4 * a ^ 2 * b - 4 * a * b ^ 2 + b ^ 3

end StrassenSpectrumObstruction

/-! ### Mandatory 100% Public-Theorem Axiom Audit -/


