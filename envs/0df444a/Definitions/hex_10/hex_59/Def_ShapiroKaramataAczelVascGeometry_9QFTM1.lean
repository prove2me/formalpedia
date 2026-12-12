-- Prove2me | Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
-- name    : ShapiroKaramataAczelVascGeometry_9QFTM1
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T15:08:59.939656+00:00
-- url     : https://prove2.me/theorems/10599010-604a-5ec6-9f89-bd63d7ee573b
-- title:
--   Core Lean 4 Definitions for Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Towers, Aczel-Bellman-Popoviciu Lorentzian Cones, Rado-Popoviciu Mean Gaps, and Vasc-Schur-Motzkin Positivity Certificates** (`ARR-2026-0ECR78DGJ99QFTM1`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ShapiroKaramataAczelVascGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-0ECR78DGJ99QFTM1`](https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry: Shapiro Cyclic Sums and Integer Refutations (n=14, 25), Karamata-Muirhead-Birkhoff SOS Tow", AIRR.SCIENCE record ARR-2026-0ECR78DGJ99QFTM1, https://airr.science/papers/ARR-2026-0ECR78DGJ99QFTM1/ — src/lean/ShapiroKaramataAczelVascGeometry.lean (definitions)

/-!
# Exact Cyclic Sum, Majorization, and Lorentzian-Cone Deficit Geometry

Standalone zero-Mathlib Lean 4.36.0 formalization (`-DwarningAsError=true`, `0 sorry`,
core axioms only) of 26 exact division-free integer SOS, cleared-denominator, and
strictly-positive integer refutation theorems across five classical pillars:

- Section 2 (Theorems 1-6): Nesbitt (n=3), Mordell-Shapiro (n=4), Shapiro (n=5),
  all-N Lagrange-Cauchy-Schwarz SOS, and exact strictly-positive integer refutations
  of Shapiro's conjecture at the sharp even (n=14) and odd (n=25) thresholds.
- Section 3 (Theorems 7-12): All-N Karamata Abel-summation majorization, Robin Hood
  T-transform convexity deficits, Muirhead degree-3 and degree-4 partition lattices,
  all-N Chebyshev monotone rearrangement, and all-N doubly-stochastic L^2 contraction.
- Section 4 (Theorems 13-17): All-N Aczel Lorentzian-cone SOS & direct uncancelled
  bound, all-N Bellman Minkowski-Lorentz reverse triangle law, rational Lorentz-boost
  invariance, and Popoviciu (1959) conjugate-exponent (p=3, q=3/2) Lorentzian-Holder SOS.
- Section 5 (Theorems 18-21): Rado (n=3, 4) additive and Popoviciu (n=3, 4)
  multiplicative incremental AM-GM tower identities with exact equality biconditionals.
- Section 6 (Theorems 22-26): Vasc (Cirtoaje) quartic cyclic 3-square SOS and exact
  heptagon root identity, global real Schur degree-4 2-square SOS, Motzkin Hilbert-17
  3-square multiplier SOS with exact sign/zero characterization, and Choi-Lam sextic
  plus all-N cyclic Laplacian cone.
-/

namespace ShapiroKaramataAczelVascGeometry

-- ============================================================================
-- SECTION 1: Core Exact Integer & Finite-Sum Primitives
-- ============================================================================

/-- 1-indexed finite sum `f 1 + f 2 + ... + f n` on `Int`. -/
def sum1 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sum1 f n + f (n + 1)

/-- 1-indexed double sum over strict pairs `1 ≤ i < j ≤ n`. -/
def sumPairs (g : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumPairs g n + sum1 (fun i => g i (n + 1)) n

-- ============================================================================
-- SECTION 2: Shapiro Cyclic Sums (n = 3, 4, 5), All-N Lagrange CS,
-- and Exact Strictly-Positive Integer Refutations (n = 14, 25) (Theorems 1-6)
-- ============================================================================

/-- Exact division-free rational arithmetic accumulator `(num, den)` representing `num / den`
    on `Int × Int` via exact cross-multiplication (pure structural kernel arithmetic, zero division). -/
def addFrac (p q : Int × Int) : Int × Int :=
  (p.1 * q.2 + q.1 * p.2, p.2 * q.2)

/-- Structural recursion helper for `shapiroSumExact` over `rem` remaining terms starting at index `i`. -/
def shapiroSumGo (xs : List Int) (n : Nat) : Nat → Nat → Int × Int → Int × Int
  | 0, _, acc => acc
  | r + 1, i, acc =>
    let xi := xs.getD i 0
    let d := xs.getD ((i + 1) % n) 0 + xs.getD ((i + 2) % n) 0
    shapiroSumGo xs n r (i + 1) (addFrac acc (xi, d))

/-- Exact Shapiro cyclic sum `∑_{i=0}^{n-1} x_i / (x_{i+1} + x_{i+2})` returned as an
    exact division-free cross-multiplied integer pair `(num, den)` for a list `xs : List Int`. -/
def shapiroSumExact (xs : List Int) : Int × Int :=
  shapiroSumGo xs xs.length xs.length 0 (0, 1)

/-- Shifted Troesch (1985) strictly positive 14-tuple refuting Shapiro's conjecture for even `n = 14`. -/
def shapiroWitness14 : List Int :=
  [1, 4201, 201, 4201, 401, 4101, 501, 3901, 401, 3801, 201, 3801, 1, 4001]

/-- Shifted Daykin (1971) strictly positive 25-tuple refuting Shapiro's conjecture for odd `n = 25`. -/
def shapiroWitness25 : List Int :=
  [1, 426, 1, 506, 1, 601, 71, 646, 206, 581, 296, 466, 321,
   356, 316, 261, 301, 181, 291, 116, 291, 61, 311, 16, 356]

-- ============================================================================
-- SECTION 3: Karamata-Muirhead Majorization, Chebyshev & Doubly-Stochastic
-- Contraction (Theorems 7-12)
-- ============================================================================

-- ============================================================================
-- SECTION 4: Aczel-Bellman-Popoviciu Lorentzian-Cone Deficits & Boost
-- Invariance (Theorems 13-17)
-- ============================================================================

-- ============================================================================
-- SECTION 5: Rado & Popoviciu Incremental AM-GM Towers (Theorems 18-21)
-- ============================================================================

-- ============================================================================
-- SECTION 6: Vasc-Schur Quartic Cyclic Cones, Motzkin Hilbert-17 Multiplier,
-- and Choi-Lam / Cyclic Laplacian Cones (Theorems 22-26)
-- ============================================================================

end ShapiroKaramataAczelVascGeometry


