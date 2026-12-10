-- Prove2me | Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T
-- name    : EuclideanMeanWidthCore_9VAR7T
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T07:51:48.238985+00:00
-- url     : https://prove2.me/theorems/16763628-13c0-5681-bd87-89d4983a4e13
-- title:
--   Core Lean 4 Definitions for Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates** (`ARR-2026-6KYEM760529VAR7T`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/EuclideanMeanWidthCore.lean` ([AIRR.SCIENCE record `ARR-2026-6KYEM760529VAR7T`](https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked 2D Euclidean Distance Kernel and Exact-Q Polygon Mean-Width, Similarity, and Budget Certificates", AIRR.SCIENCE record ARR-2026-6KYEM760529VAR7T, https://airr.science/papers/ARR-2026-6KYEM760529VAR7T/ (DOI: 10.5281/zenodo.24651603) — lean/EuclideanMeanWidthCore.lean (definitions)

/-
  EuclideanMeanWidthCore.lean — Standalone Zero-Import Lean 4.36.0 Formalization for
  ARR-2026-6KYEM760529VAR7T v2:
  1. Universal Arbitrary-Dimension d in Nat Euclidean Lagrange Identity, Cauchy-Schwarz,
     Squared-Distance Translation & Homogeneity Invariance, and Exact Radical-Free Triangle
     Inequality (r_u >= 0, r_v >= 0, ||u||^2 <= r_u^2, ||v||^2 <= r_v^2 => ||u+v||^2 <= (r_u+r_v)^2).
  2. Universal 2D Exact Pythagorean Parametrization & Rational Collinear Subdivision Additivity:
     for any 2D points A, B and rational parameter t = p/q in [0, 1], Q = (1 - t) A + t B
     satisfies exact squared-distance splitting on the segment AB.
  3. Universal Arbitrary-n (n >= 1) Finite Point-Set Directional Support Function & Width Laws
     over Z (exact maxFin / minFin over Fin n):
     - Translation invariance: width_u(S + t) = width_u(S) for ALL n >= 1, S, t, u.
     - Non-negative similarity scaling: width_u(c * S) = c * width_u(S) for ALL c >= 0.
     - Minkowski-sum exact additivity: width_u(S + T) = width_u(S) + width_u(T) (via support
       additivity h_u(S + T) = h_u(S) + h_u(T) over Fin n x Fin m)!
  4. Universal Arbitrary-n Finite Edge-Length Sum Monotonicity & Scaling Linearity:
     any componentwise-dominated edge-length sequence (l'_i <= l_i for all i in Fin n)
     satisfies sum_i l'_i <= sum_i l_i, and scaling edges by any factor c scales sum_i (c * l_i) = c * sum_i l_i.

  Compiles standalone with `lean -DwarningAsError=true` (0 imports, 0 sorry, 0 custom axioms).
-/

namespace EuclideanMeanWidthCore

/-! ## Section 1: Arbitrary-Dimension Finite Sums & Directional Support Extrema -/

def sumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-! ## Section 2: Arbitrary-Dimension Euclidean Dot Product, Cauchy-Schwarz & Triangle Inequality -/

def dotD (d : Nat) (u v : Fin d → Int) : Int :=
  sumInt d (fun i => u i * v i)

def normSqD (d : Nat) (u : Fin d → Int) : Int :=
  dotD d u u

/-! ## Section 3: Exact 2D Pythagorean Parametrization & Collinear Subdivision Identity -/

/-! ## Section 4: Universal Finite Point-Set Support Function, Directional Width & Minkowski Additivity -/

def maxFin : (n : Nat) → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | m + 1, f => max (maxFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

def minFin : (n : Nat) → (Fin (n + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.zero_lt_one⟩
  | m + 1, f => min (minFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)

/-- Exact directional width of a nonempty finite point set S : Fin (n+1) -> Z^2 in direction u = (ux, uy). -/
def dirWidth2D (n : Nat) (S : Fin (n + 1) → Int × Int) (u : Int × Int) : Int :=
  maxFin n (fun i => (S i).1 * u.1 + (S i).2 * u.2) -
  minFin n (fun i => (S i).1 * u.1 + (S i).2 * u.2)

end EuclideanMeanWidthCore


