-- Prove2me | Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F
-- name    : MetricGraphVertexZetaSharp_8PK95F
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T10:20:15.966327+00:00
-- url     : https://prove2.me/theorems/bb0ed1c1-77f5-57ff-8bad-6a1fab17bd1e
-- title:
--   Core Lean 4 Definitions for Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star K
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs** (`ARR-2026-1EFAR77BXS8PK95F`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/MetricGraphVertexZetaSharp.lean` ([AIRR.SCIENCE record `ARR-2026-1EFAR77BXS8PK95F`](https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean (definitions)

/-
  MetricGraphVertexZetaSharp.lean
  Zero-dependency Lean 4.36.0 formalization resolving the page-8 open problem of
  Jorgenson, Karlsson, & Smajlovic (arXiv:2611.37890v1) and establishing:
    (1) Infinite d-star bound state lambda_*(d) = d^2/(d-1) > 4, exact hub & ray
        eigenvector equations, exact l^2 norm (d-1)/(d-2), hypergeometric square
        identity, and Poisson-Jensen log-determinant cancellation recovering Thm 2(5);
    (2) Exact Catalan-algebraic generating function master identity
        G_d(t(1-t)) = (2-d)/4 + d(d-2) t^2(1-t) / ((1-dt)(1-2t)^2) for ALL d, t in Z,
        exact Lagrange coefficients a_{m,k} > 0, monicity, subleading slope m+2,
        universal sign trichotomy, and executable certificate through m=7;
    (3) Universal all-positive-integer closed form
        c_d(n) = (1/2)*((d-1)/d^2)^n - d/4^(n+1) for ALL d >= 1, ALL n >= 1,
        with exact sign classification c_d(n) = 0 <-> d = 2 and c_d(n) < 0 for all d != 2;
    (4) Exact all-d, all-k Dipole D_{d,k} (chi = 2 - d <= 0) AND Subdivided d-Star
        S_{d,k} (chi = +1) Kirchhoff spectral zeta(1) Laurent decompositions, proving
        both the macroscopic O(k) Euler-Maclaurin/chi-volume shift (negative on D_{d,k},
        strictly positive on S_{d,k}) and discrete dispersion -1/12 omitted in JKS p. 8.

  Axiom discipline: zero sorry, zero warnings (-DwarningAsError=true), zero Classical.choice.
-/

namespace MetricGraphVertexZetaSharp

-- ============================================================================
-- Section 1: Infinite d-Star Bound State & Poisson-Jensen Identities (All d)
-- ============================================================================

-- ============================================================================
-- Section 2: Exact Catalan Master Algebraic Identities (All d, t in Int)
-- ============================================================================

-- ============================================================================
-- Section 3: Exact Positive Integer Polynomials Q_m(d) & All-m Positivity
-- ============================================================================

def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n k + binomNat n (k + 1)

/-- Exact Lagrange-inversion coefficient a_{m, k} = sum_{j=0}^{m-k-2} 2^j * C(2m-k-3-j, m-1). -/
def coeffQmAux (m k : Nat) : Nat → Nat
  | 0 => binomNat (2 * m - k - 3) (m - 1)
  | j + 1 => (2 ^ (j + 1)) * binomNat (2 * m - k - 3 - (j + 1)) (m - 1) + coeffQmAux m k j

def coeffQm (m k : Nat) : Nat :=
  coeffQmAux m k (m - k - 2)

/-- Exact polynomial evaluation Q_m(d) = sum_{k=0}^{m-2} a_{m,k} * d^k. -/
def evalQm (m d : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => coeffQm m 0
    | k + 1 => coeffQm m (k + 1) * (d ^ (k + 1)) + go k
  go (m - 2)

/-- Exact signed c_d(-m) via Birman-Krein cleared by 4*(d-1)^m for d >= 3. -/
def bkSumTerm (d m : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 =>
      let j := k
      binomNat (2 * j) j * (d ^ (2 * (m - 1 - j))) * ((d - 1) ^ j) + go k
  go m

def bkMatchesLagrange (d m : Nat) : Bool :=
  let lhs := 4 * ((d - 1) ^ m) * (d * (d - 2) * evalQm m d) + d * (4 ^ m) * ((d - 1) ^ m)
  let rhs := 2 * (d ^ (2 * m)) + 2 * d * (d - 2) * bkSumTerm d m
  lhs == rhs

-- ============================================================================
-- Section 4: Universal All-Positive-Integer Closed Form c_d(n) Sign Theorem
-- ============================================================================

-- ============================================================================
-- Section 5: Exact All-d, All-k Dipole D_{d,k} & Subdivided Star S_{d,k}
--            Kirchhoff Spectral Zeta(1) Laurent Decompositions
-- ============================================================================

end MetricGraphVertexZetaSharp


