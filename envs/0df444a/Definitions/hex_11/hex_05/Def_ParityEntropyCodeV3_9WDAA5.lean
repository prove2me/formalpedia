-- Prove2me | Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5
-- name    : ParityEntropyCodeV3_9WDAA5
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T13:51:01.795651+00:00
-- url     : https://prove2.me/theorems/11051426-6493-5314-a5c9-9f1eb4366f09
-- title:
--   Core Lean 4 Definitions for Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Sep
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions** (`ARR-2026-5HRC3PS9HZ9WDAA5`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ParityEntropyCodeV3.lean` ([AIRR.SCIENCE record `ARR-2026-5HRC3PS9HZ9WDAA5`](https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean (definitions)

/-
  ParityEntropyCodeV3.lean
  Standalone Mathlib-free Lean 4.36.0 formalization for AIRR record
  ARR-2026-5HRC3PS9HZ9WDAA5 (v3):
  "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for
   Parity-Perturbed Boolean Laws: Complete Heat-Bath Spectra,
   Strict Entropy-LSI Separation, and k-Wise Independent Code Obstructions"

  Zero external dependencies, zero sorry, zero native_decide, zero custom axioms.
-/

namespace ParityEntropyCodeV3

-- ============================================================================
-- Section 0: Boolean Hypercube, Walsh Characters, and Microscopic Parity Law
-- ============================================================================

/-- Spin bit in {-1, +1} at coordinate j of bitmask x. -/
def spinBit (x j : Nat) : Int :=
  if (x >>> j) % 2 == 0 then 1 else -1

/-- Walsh character chi_S(x) = prod_{j in S} spinBit(x, j) for S, x < 2^n. -/
def walsh : Nat -> Nat -> Nat -> Int
  | 0, _, _ => 1
  | n + 1, S, x =>
    let tail := walsh n S x
    if (S >>> n) % 2 == 1 then spinBit x n * tail else tail

/-- Full parity character chi_{[n]}(x) = prod_{j=0}^{n-1} spinBit(x, j). -/
def fullParity : Nat -> Nat -> Int
  | 0, _ => 1
  | n + 1, x => spinBit x n * fullParity n x

/-- Bitwise complement mask S^c = (2^n - 1) ^^^ S on {0, ..., n-1}. -/
def compMask (n S : Nat) : Nat := (2 ^ n - 1) ^^^ S

/-- Unnormalized microscopic parity weight w(x) = q + p * chi_{[n]}(x)
    representing 2^n * q * mu_{p/q}(x) for t = p/q with |p| < q. -/
def parityWeight (n : Nat) (q p : Int) (x : Nat) : Int :=
  q + p * fullParity n x

/-- Sum of an Int-valued function over x in {0, ..., m - 1}. -/
def sumRange : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | m + 1, f => sumRange m f + f m

/-- Subset rate sum a_S = sum_{j in S, j < n} rho(j). -/
def rateSum : Nat -> (Nat -> Int) -> Nat -> Int
  | 0, _, _ => 0
  | n + 1, rho, S =>
    rateSum n rho S + if (S >>> n) % 2 == 1 then rho n else 0

/-- Popcount of low n bits of mask S. -/
def popcount : Nat -> Nat -> Nat
  | 0, _ => 0
  | n + 1, S => popcount n S + if (S >>> n) % 2 == 1 then 1 else 0

-- ============================================================================
-- Helper Lemmas for Bitwise Algebra & Finite Sums
-- ============================================================================

-- ============================================================================
-- Theorem 1: Walsh Orthogonality, Proper Marginal Uniformity,
--            Exact mu_t-Gram Orthogonality, Microscopic Heat-Bath Action,
--            Complete Block Spectrum, and Exact Coordinate-Test Sandwich
-- ============================================================================

/-- Microscopic scaled generator action (2 * q * (H f)(x)) summed over sites 0..k-1. -/
def scaledGeneratorPrefix (n : Nat) (q p : Int) (rho : Nat -> Int) (f : Nat -> Int) (x : Nat) :
    Nat -> Int
  | 0 => 0
  | k + 1 =>
    scaledGeneratorPrefix n q p rho f x k +
      rho k * (2 * q * f x - (parityWeight n q p x * f x +
        parityWeight n q p (x ^^^ (1 <<< k)) * f (x ^^^ (1 <<< k))))

-- ============================================================================
-- Theorem 2: Exact LSI Cancellation, ET-vs-LSI Strict Separation (n >= 4),
--            and Monotonicity Reduction
-- ============================================================================

-- ============================================================================
-- Theorem 3: General [n, k, d] Linear-Code Parity Laws —
--            Dual-Distance Marginal Uniformity & Exact Signed-Indicator Rayleigh
-- ============================================================================

/-- Sum of Walsh characters over a list of dual codewords C^perp \ {0}. -/
def dualCodeSum (n : Nat) (duals : List Nat) (x : Nat) : Int :=
  match duals with
  | [] => 0
  | c :: rest => walsh n c x + dualCodeSum n rest x

/-- Microscopic code weight (2^n * q * mu_{C, p/q}(x)) = (q - p) + (if inC x then p * pow2r else 0). -/
def codeWeight (q p pow2r : Int) (inC : Nat -> Bool) (x : Nat) : Int :=
  (q - p) + if inC x then p * pow2r else 0

/-- Microscopic signed balanced subcode observable g = 1_{C_0} - 1_{C \ C_0}. -/
def signedSubcodeInd (inC inC0 : Nat -> Bool) (x : Nat) : Int :=
  if inC0 x then 1 else if inC x then -1 else 0

/-- Sum of rates rho(0) + ... + rho(k - 1). -/
def totalRateSum (rho : Nat -> Int) : Nat -> Int
  | 0 => 0
  | k + 1 => totalRateSum rho k + rho k

/-- Twice the cleared-denominator microscopic Dirichlet form sum over coordinates 0..k-1:
    sum_{i < k} rho(i) * sum_{x < 2^n} w(x) * w(x ^^^ 2^i) * (g(x) - g(x ^^^ 2^i))^2. -/
def microCodeDir2Prefix (n : Nat) (rho : Nat -> Int) (q p pow2r : Int)
    (inC inC0 : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | k + 1 =>
    microCodeDir2Prefix n rho q p pow2r inC inC0 k +
      rho k * sumRange (2 ^ n) (fun x =>
        let y := x ^^^ (1 <<< k)
        let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
        codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d))

-- ============================================================================
-- Zero-Axiom Concrete Kernel Certificates (Hamming [7,4,3], Extended [8,4,4],
-- and Exact n=2,3,4 Spectral/Entropic Benchmarks)
-- ============================================================================

/-- Parity-check predicate for the [7, 4, 3] Hamming code (columns 1..7 in binary). -/
def isHamming743 (x : Nat) : Bool :=
  let popMod2 (m : Nat) : Nat := (popcount 7 m) % 2
  (popMod2 (x &&& 0b1010101) == 0) &&
  (popMod2 (x &&& 0b1100110) == 0) &&
  (popMod2 (x &&& 0b1111000) == 0)

/-- The 7 nonzero dual codewords of the [7, 4, 3] Hamming code (the [7, 3, 4] Simplex code). -/
def hamming743Duals : List Nat :=
  [0b1010101, 0b1100110, 0b0110011, 0b1111000, 0b0101101, 0b0011110, 0b1001011]

/-- Parity-check predicate for the [8, 4, 4] self-dual extended Hamming code. -/
def isExtHamming844 (x : Nat) : Bool :=
  isHamming743 (x &&& 0b1111111) && ((popcount 8 x) % 2 == 0)

end ParityEntropyCodeV3


