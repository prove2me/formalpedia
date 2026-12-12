-- Prove2me | Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
-- name    : QuditBH_8X0BP3
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:55:18.594875+00:00
-- url     : https://prove2.me/theorems/ff42f37f-f62a-54e6-8407-9a930018544f
-- title:
--   Core Lean 4 Definitions for Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems** (`ARR-2026-6Q7ZC60VX78X0BP3`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/QuditBH.lean` ([AIRR.SCIENCE record `ARR-2026-6Q7ZC60VX78X0BP3`](https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean (definitions)

/-!
# Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative
# Bohnenblust-Hille Inequalities for Qudit Systems

Standalone Mathlib-free Lean 4.36.0 formalization (`Init` only, `-DwarningAsError=true`,
zero `sorry`, zero `native_decide`, zero external dependencies; 36 formalized theorems,
all 36 audited in `AuditAxioms.lean`: 11 axiom-free, 20 using `[propext, Quot.sound]`,
and 5 using `[propext, Classical.choice, Quot.sound]`).

Formalizes the universal discrete algebraic, combinatorial, spectral, and
number-theoretic cores of Theorems 2.1, 3.3, 4.2, 5.2, and 6.1 (and Proposition 3.4)
across all local dimensions `K >= 2` and degrees `d >= 1`.
-/

namespace QuditBH

/-! ## Section 1: Theorem 2.1 — Basis-Equivalence Exponent & Support Monotonicity -/

/-! ## Section 2: Theorem 3.3 — Universal Cyclic 1-Factorization of `K_K` for ALL `K >= 2` -/

/-- Canonical edge color in the cyclic 1-factorization of `K_K` for odd `K`:
    `c(u, v) = (u + v) mod K`. -/
def oddEdgeColor (K u v : Nat) : Nat := (u + v) % K

/-- Canonical edge color in the cyclic 1-factorization of `K_K` for even `K = 2r >= 2`
    (with odd modulus `n = K - 1 = 2r - 1` and infinity vertex `K - 1`):
    - if `v = K - 1`, color is `(2 * u) % (K - 1)`;
    - if `v < K - 1`, color is `(u + v) % (K - 1)`. -/
def evenEdgeColor (K u v : Nat) : Nat :=
  if v = K - 1 then (2 * u) % (K - 1) else (u + v) % (K - 1)

/-- Off-diagonal Gell-Mann color class count `m_K`: `2(K - 1)` for even `K`, `2K` for odd `K`. -/
def gmOffDiagColors (K : Nat) : Nat :=
  if K % 2 = 0 then 2 * (K - 1) else 2 * K

/-! ## Section 3: Theorem 3.3 & Prop. 3.4 — Cartan Monotonicity & Discrete Samuelson Inequality -/

/-- Integer list sum. -/
def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

/-- Integer list sum of squares. -/
def listSumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

/-- Sum of squared differences `sum_{y in xs} (x - y)^2`. -/
def sumDiffSq (x : Int) : List Int -> Int
  | [] => 0
  | y :: ys => (x - y) * (x - y) + sumDiffSq x ys

/-! ## Section 4: Theorem 4.2 — Symplectic Subgroup Equivalence in `Z_K^2` for ALL `K >= 2` -/

/-! ## Section 5: Theorem 5.2 — Universal Complex-Hadamard Walk Exponents & Disjointness -/

/-- Optimal register-A qudit count `m(d)` for the Complex-Hadamard Walk `U_{K,d}` (`d >= 2`). -/
def walkM (d : Nat) : Nat :=
  if d = 2 then 1 else (d + 2) / 2

/-- Optimal auxiliary-layer count `k(d) = d - m(d)` for `U_{K,d}` (`d >= 2`). -/
def walkK (d : Nat) : Nat :=
  d - walkM d

/-! ## Section 6: Theorem 6.1 — Exact `n=2` Bell Nuclear-Norm Identity & Rational `n=3` Witness -/

/-- Exact integer absolute value as `Int`. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

/-- Exact integer matrix `M = 50 * R` where `R in SO(3, Q)` is the order-3 rotation
    by `2*pi/3` around axis `v = (7, 5, 1)` (`||v||^2 = 75 = 3 * 5^2`):
    `M = -25 * I_3 + v * v^T + 5 * [v]_x`. -/
def rot50 : Nat -> Nat -> Int
  | 0, 0 => 24   -- -25 + 49 + 0
  | 0, 1 => 30   -- 0 + 35 - 5
  | 0, 2 => 32   -- 0 + 7 + 25
  | 1, 0 => 40   -- 0 + 35 + 5
  | 1, 1 => 0    -- -25 + 25 + 0
  | 1, 2 => -30  -- 0 + 5 - 35
  | 2, 0 => -18  -- 0 + 7 - 25
  | 2, 1 => 40   -- 0 + 5 + 35
  | 2, 2 => -24  -- -25 + 1 + 0
  | _, _ => 0

/-- Exact matrix multiplication entry `(A * B)_{i, j}` for 3x3 integer matrices. -/
def matMul3 (A B : Nat -> Nat -> Int) (i j : Nat) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-! ## Section 7: Kernel-Checked Composite-`K` Projective Line `P^1(Z_K)` Coverings -/

/-- Exact Dedekind `psi(K)` verification and complete `Z_K^2` covering by cyclic subgroups
    of order `K` for composite `K in {4, 6, 8, 9, 10, 12}` (pure kernel `decide`). -/
def coversAll (K : Nat) (gens : List (Nat × Nat)) : Bool :=
  (List.range K).all fun l' =>
    (List.range K).all fun m' =>
      gens.any fun g =>
        (List.range K).any fun k =>
          (k * g.1) % K == l' && (k * g.2) % K == m'

end QuditBH


