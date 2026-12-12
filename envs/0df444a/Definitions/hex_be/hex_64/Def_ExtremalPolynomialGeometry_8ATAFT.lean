-- Prove2me | Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
-- name    : ExtremalPolynomialGeometry_8ATAFT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:30:15.114104+00:00
-- url     : https://prove2.me/theorems/be64c512-4d13-58b6-ad35-6fe3c15c6d79
-- title:
--   Core Lean 4 Definitions for Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices, Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry** (`ARR-2026-5R5PWZ7K2Y8ATAFT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ExtremalPolynomialGeometry.lean` ([AIRR.SCIENCE record `ARR-2026-5R5PWZ7K2Y8ATAFT`](https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Polynomial and Approximation Geometry: Chebyshev-Lobatto Markov Deficits, All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gra", AIRR.SCIENCE record ARR-2026-5R5PWZ7K2Y8ATAFT, https://airr.science/papers/ARR-2026-5R5PWZ7K2Y8ATAFT/ — src/lean/ExtremalPolynomialGeometry.lean (definitions)

/-!
# Exact Extremal Polynomial & Approximation Geometry (Standalone Zero-Mathlib Lean 4.36.0)

Machine-checked formal certificates for all five main theorems of:
  "Exact Extremal Polynomial & Approximation Geometry: Chebyshev-Lobatto Markov Deficits,
   All-Order L^2 Nikolskii-Markov Laws, Tridiagonal-Inverse L^2 Markov Gram Matrices,
   Non-Asymptotic Schmidt-Markov Spectral Sandwiches, and Ultraspherical Turan Geometry"

Zero external imports (zero Mathlib), zero `sorry`, `-DwarningAsError=true`, core axioms only.
Every one of the 26 public theorems is audited 1:1 in `AuditAxioms.lean`.
-/

namespace ExtremalPolynomialGeometry

/-! ### Section 2: Chebyshev-Lobatto Markov-Duffin-Schaeffer Deficit & Quantitative Stability -/

/-- Signed Chebyshev-Lobatto node record (w_j, sgn_j, p_j), where sgn_j in {-1, 1}
    represents (-1)^j = T_n(x_j), w_j = l_j^{(k)}(x), and p_j = P(x_j). -/
def absWeightSum : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.2.1 * t.1 + absWeightSum ts

def weightedEvalSum : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => t.1 * t.2.2 + weightedEvalSum ts

def markovDeficitSum (M : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => (t.2.1 * t.1) * (M - t.2.1 * t.2.2) + markovDeficitSum M ts

def residualSum (M : Int) : List (Int × Int × Int) → Int
  | [] => 0
  | t :: ts => (M - t.2.1 * t.2.2) + residualSum M ts

/-- Standard factorial on Nat. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Numerator and odd-double-factorial denominator of V. A. Markov's boundary derivative
    T_n^{(k)}(1) = prod_{j=0}^{k-1} (n^2 - j^2) / (2k - 1)!!. -/
def markovNum (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => markovNum n k * (n * n - k * k)

def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => oddDoubleFact k * (2 * k + 1)

/-! ### Section 3: Exact All-Order L^2([-1,1]) Nikolskii-Markov Law & Reproducing-Kernel Deficit -/

/-- Exact partial sums for r = 0, 1, 2 L^2([-1,1]) Nikolskii-Markov constants. -/
def nikSumR0 : Nat → Nat
  | 0 => 1
  | n + 1 => nikSumR0 n + (2 * (n + 1) + 1)

def nikSumR1 : Nat → Nat
  | 0 => 0
  | n + 1 => nikSumR1 n + (2 * (n + 1) + 1) * (n + 1) ^ 2 * (n + 2) ^ 2

def nikSumR2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => nikSumR2 (n + 1) + (2 * (n + 2) + 1) * ((n + 1) * (n + 2) * (n + 3) * (n + 4)) ^ 2

/-! ### Section 4: Exact Green Structure, Tridiagonal Inverses, Traces & Determinants of H^{(n)} and G^{(n)} -/

/-- Exact integer-scaled traces of Legendre H^{(n)} and Chebyshev G^{(n)}. -/
def legTrace2 : Nat → Nat
  | 0 => 0
  | n + 1 => legTrace2 n + (2 * (n + 1) + 1) * (n + 1) * (n + 2)

def chebTrace : Nat → Nat
  | 0 => 0
  | n + 1 => chebTrace n + 2 * (n + 1) ^ 3

/-- Exact rational partial-fraction sums (numerator, denominator) for Tr((H^{(n)})^{-1}):
    S1(n) = sum_{k=1}^n 1/((2k-1)(2k+1)) = n / (2n + 1),
    S2(m) = sum_{k=1}^m 1/((2k+1)(2k+3)) = m / (3 * (2m + 3)). -/
def invTraceStepA : Nat → Nat × Nat
  | 0 => (0, 1)
  | n + 1 =>
    let (p, q) := invTraceStepA n
    let d := (2 * n + 1) * (2 * n + 3)
    (p * d + q, q * d)

def invTraceStepB : Nat → Nat × Nat
  | 0 => (0, 1)
  | m + 1 =>
    let (p, q) := invTraceStepB m
    let d := (2 * m + 3) * (2 * m + 5)
    (p * d + q, q * d)

/-- Recursive determinants of H^{(n)} and G^{(n)}. -/
def legDetRec : Nat → Nat
  | 0 => 1
  | n + 1 => legDetRec n * ((2 * n + 1) * (2 * n + 3))

def chebDetRec : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n + 2 => chebDetRec (n + 1) * (4 * (n + 2) ^ 2)

/-! ### Section 5: Non-Asymptotic Two-Sided Spectral Sandwiches for Schmidt & Chebyshev L^2 Markov Constants -/

/-- Exact parity-block trace sum 2 * Tr(H_par^{(n)}), Legendre Rayleigh numerator 2 * v^T H_par v,
    and Chebyshev parity-block sums W4 = v_G^T v_G, chebParFrob = Tr((G_par)^2), chebParRayleigh = v_G^T G_par v_G. -/
def legParTrace2 : Nat → Nat
  | 0 => 0
  | 1 => 6
  | n + 2 => legParTrace2 n + (2 * (n + 2) + 1) * (n + 2) * (n + 3)

def legParDiagWeightSum : Nat → Nat
  | 0 => 0
  | 1 => 3 * 1 * 4
  | n + 2 => legParDiagWeightSum n + (2 * (n + 2) + 1) * ((n + 2) * (n + 3)) ^ 2

def legParFrob4 : Nat → Nat
  | 0 => 0
  | 1 => 36
  | n + 2 =>
    legParFrob4 n
      + ((2 * (n + 2) + 1) * (n + 2) * (n + 3)) ^ 2
      + 2 * (2 * (n + 2) + 1) * legParDiagWeightSum n

def legParRayleigh2 : Nat → Nat
  | 0 => 0
  | 1 => 72
  | n + 2 =>
    legParRayleigh2 n
      + (2 * (n + 2) + 1) ^ 2 * ((n + 2) * (n + 3)) ^ 3
      + 2 * (2 * (n + 2) + 1) * (n + 2) * (n + 3) * legParDiagWeightSum n

def chebParW4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => chebParW4 n + (n + 2) ^ 4

def chebParFrob : Nat → Nat
  | 0 => 0
  | 1 => 4
  | n + 2 => chebParFrob n + 4 * (n + 2) ^ 6 + 8 * (n + 2) ^ 2 * chebParW4 n

def chebParRayleigh : Nat → Nat
  | 0 => 0
  | 1 => 2
  | n + 2 => chebParRayleigh n + 2 * (n + 2) ^ 7 + 4 * (n + 2) ^ 3 * chebParW4 n

/-! ### Section 6: Ultraspherical Turan Boundary Universality & Exact Shifted-Index Chebyshev Laws -/

/-- Recursive integer Chebyshev polynomials T_n(x), U_n(x), and shifted U0_n(x) (U0_0 = 0, U0_{n+1} = U_n). -/
def chebT : Nat → Int → Int
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

def chebU0 : Nat → Int → Int
  | 0, _ => 0
  | n + 1, x => chebU n x

end ExtremalPolynomialGeometry


