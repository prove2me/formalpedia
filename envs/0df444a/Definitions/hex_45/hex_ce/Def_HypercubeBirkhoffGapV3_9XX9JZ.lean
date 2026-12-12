-- Prove2me | Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
-- name    : HypercubeBirkhoffGapV3_9XX9JZ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T00:25:34.528096+00:00
-- url     : https://prove2.me/theorems/45cecdf8-9484-56d9-9e89-31121ec6d258
-- title:
--   Core Lean 4 Definitions for Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of S
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels** (`ARR-2026-1A608PTGTC9XX9JZ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/HypercubeBirkhoffGapV3.lean` ([AIRR.SCIENCE record `ARR-2026-1A608PTGTC9XX9JZ`](https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|beta|L), Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels", AIRR.SCIENCE record ARR-2026-1A608PTGTC9XX9JZ, https://airr.science/papers/ARR-2026-1A608PTGTC9XX9JZ/ (DOI: 10.5281/zenodo.24659600) — src/lean/HypercubeBirkhoffGapV3.lean (definitions)

/-
  HypercubeBirkhoffGapV3.lean — Standalone Mathlib-Free Lean 4.36.0 Formalization
  for AIRR Record ARR-2026-1A608PTGTC9XX9JZ v3:
    "Sharp Birkhoff-Hopf Contraction, Exact Gap Infimum 1 - tanh(|β|L),
     Sylvester Inertia, and Full-Spectrum Analysis of Source-Weighted Hypercube Kernels"

  Zero Mathlib, compiled with `-DwarningAsError=true`, zero `sorry`, zero `native_decide`,
  zero custom axioms.
-/

namespace HypercubeBirkhoffGapV3

/-! ## Section 1: Exact Rational Type `Q` and Pure-Core Algebraic Helpers -/

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
deriving Repr

def qLt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def qLe (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance (a b : Q) : Decidable (qLt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))
instance (a b : Q) : Decidable (qLe a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

def sumFin (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumFin f m + f m

/-- Spin value `spinBit k j ∈ {-1, 1}` of bit `j` of hypercube vertex `k : Nat`. -/
def spinBit (k j : Nat) : Int := if (k / (2 ^ j)) % 2 = 0 then 1 else -1

/-! ## Section 2: Theorem 1 — End-to-End Dimension-Independent Birkhoff-Hopf-Ostrowski Contraction Theorem
    Proved purely in Lean 4 core (zero Mathlib, zero calculus) in cleared-denominator rational/integer form:
    Given ANY `N × N` positive constant-row-sum matrix `P` (representing `R * P_stoch` with row sum `R > 0`)
    whose cross-ratios satisfy `kden^2 * P r j * P s k <= knum^2 * P r k * P s j` (for rational `κ = knum/kden >= 1`):
    1. Exact Birkhoff-Hopf quadratic identity & contraction (both non-strict and STRICT!).
    2. Exact row-pair total-variation bound `(knum + kden) * TV(r, s) <= (knum - kden) * R` (strict `<` if any
       split pair `(j0 ∈ S_+, k0 ∈ S_-)` has strict cross-ratio `< κ^2`).
    3. Exact oscillation & subdominant eigenvalue contraction: for ANY eigenvector `z` with `P z = lam2 * z`
       (`lam1 = R > 0`, `z_min < z_max`), `(knum + kden) * |lam2| <= (knum - kden) * R` (and strict `<` when
       strict cross-ratio holds)! -/

/-- Positive-part mass of row `r` over the split `S_+ = {j < N | P r j >= P s j}`. -/
def posPartSum (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then P r j else 0) N

/-- Matching mass of row `s` over `S_+ = {j < N | P r j >= P s j}`. -/
def posPartSumOther (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then P s j else 0) N

/-- Negative-part mass of row `r` over `S_- = {j < N | P r j < P s j}`. -/
def negPartSum (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then 0 else P r j) N

/-- Matching mass of row `s` over `S_- = {j < N | P r j < P s j}`. -/
def negPartSumOther (P : Nat → Nat → Int) (N r s : Nat) : Int :=
  sumFin (fun j => if P s j ≤ P r j then 0 else P s j) N

/-! ## Section 3: Theorem 2 — Hypercube Cross-Ratio Weight Invariance, Exact Maximum `4*L`, & Strict Submaximality for `L >= 2` -/

/-- Exact integer cross-ratio exponent `∑_{j<L} (σ_j - σ'_j) * (τ_j - τ'_j)` for spin vectors `σ, σ', τ, τ' : Nat → Int`. -/
def hypercubeCrossExp (σ σ' τ τ' : Nat → Int) (L : Nat) : Int :=
  sumFin (fun j => (σ j - σ' j) * (τ j - τ' j)) L

/-! ## Section 4: Theorem 3 — Exact Two-Corner Antipodal Sharpness & Non-Asymptotic Finite-ε Gap Sandwich -/

/-! ## Section 5: Theorem 4 — Exact Walsh-Hadamard Kronecker Spectrum & Sylvester Inertia `(2^(L-1), 2^(L-1), 0)` -/

/-- Walsh character `χ_S(k) = ∏_{j ∈ S} spinBit k j` indexed by bitmask `S : Nat`. -/
def walshChar (S k : Nat) : Nat → Int
  | 0 => 1
  | L + 1 => walshChar S k L * (if (S / (2 ^ L)) % 2 = 1 then spinBit k L else 1)

/-- Kronecker hypercube kernel entry `K_{a,b,L}(i, j) = ∏_{m=0}^{L-1} (if spinBit i m = spinBit j m then a else b)`. -/
def kronKernel (a b : Int) (i j : Nat) : Nat → Int
  | 0 => 1
  | L + 1 => kronKernel a b i j L * (if spinBit i L = spinBit j L then a else b)

/-- Popcount `|S|` of subset bitmask `S` on `{0, ..., L-1}`. -/
def popcount (S : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => popcount S L + (if (S / (2 ^ L)) % 2 = 1 then 1 else 0)

/-- Exact Kronecker eigenvalue `(a + b)^(L - |S|) * (a - b)^|S|`. -/
def kronEig (a b : Int) (S L : Nat) : Int :=
  (a + b) ^ (L - popcount S L) * (a - b) ^ (popcount S L)

/-! ## Section 6: Finite Zero-Axiom Kernel Benchmark Certificates -/

end HypercubeBirkhoffGapV3


