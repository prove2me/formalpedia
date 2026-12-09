-- Prove2me | Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
-- name    : CriticalSparseQ2Core_8PXTTR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T15:25:55.388604+00:00
-- url     : https://prove2.me/theorems/46965a95-9f65-5e12-b412-95ee8e94acc8
-- title:
--   Core Lean 4 Definitions for Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Fai
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/CriticalSparseQ2Core.lean` ([AIRR.SCIENCE record `ARR-2026-35FG77E8VH8PXTTR`](https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean (definitions)

/-
  CriticalSparseQ2Core.lean — Standalone Mathlib-free Constructive Lean 4.36.0 Core
  Frontier F26 (ARR-2026-35FG77E8VH8PXTTR):
  "Complete Characterization of Two Distinct Eigenvalues at the Critical
   Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts
   and Closed-Form Spectral Drops"

  Strictly constructive: 0 Classical.choice, 0 sorryAx, 0 Lean.ofReduceBool,
  compiles with `lean -DwarningAsError=true`.
-/

namespace CriticalSparseQ2

-- ============================================================================
-- Section 1: Constructive Finite Integer Summation Primitives
-- ============================================================================

def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => intSum m f + f m

def delta (i j : Nat) : Int := if i = j then 1 else 0

-- ============================================================================
-- Section 2: Lemma 2.1 — Exact Scaled Parseval-Involution Identity (General n, d)
-- ============================================================================

def rowDot (d : Nat) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  intSum d (fun k => U i k * U j k)

def colDot (n : Nat) (U : Nat → Nat → Int) (a b : Nat) : Int :=
  intSum n (fun t => U t a * U t b)

def scaledInv (d : Nat) (S : Int) (U : Nat → Nat → Int) (i j : Nat) : Int :=
  2 * rowDot d U i j - S * delta i j

-- ============================================================================
-- Section 3: Lemma 2.2 — Exact Obstructions at e(Gbar) = n - 2
-- ============================================================================

-- ============================================================================
-- Section 4: Lemma 2.3 — 1-Chord-1-Dimension Faithful Lift (General d)
-- ============================================================================

def chordLift (d a b : Nat) (U : Nat → Nat → Int) (i k : Nat) : Int :=
  if k < d then U i k
  else if k = d then
    if i = a then 1
    else if i = b then -rowDot d U a b
    else 0
  else 0

-- ============================================================================
-- Section 5: Lemma 2.4 & Step 1 — Spectral-Drop & Degeneracy-Excess Bounds
-- ============================================================================

/-- The 3×3 Gram matrix `G_0` with diagonal `(g1, g2, g3)` and off-diagonal `-w_i w_j`. -/
def g0Mat (g1 g2 g3 w1 w2 w3 : Int) (i j : Fin 3) : Int :=
  match i.val, j.val with
  | 0, 0 => g1
  | 1, 1 => g2
  | 2, 2 => g3
  | 0, 1 => -(w1 * w2)
  | 1, 0 => -(w2 * w1)
  | 0, 2 => -(w1 * w3)
  | 2, 0 => -(w3 * w1)
  | 1, 2 => -(w2 * w3)
  | _, _ => -(w3 * w2)

/-- Cleared-denominator diagonal entries `(r1*r2*r3) * (1/r_i)` for `D_a`. -/
def dScaled (r1 r2 r3 : Int) (i : Fin 3) : Int :=
  match i.val with
  | 0 => r2 * r3
  | 1 => r1 * r3
  | _ => r1 * r2

/-- Cleared-denominator entries `(r1*r2*r3) * (w_i/r_i)` for `u`. -/
def uScaled (w1 w2 w3 r1 r2 r3 : Int) (i : Fin 3) : Int :=
  match i.val with
  | 0 => w1 * (r2 * r3)
  | 1 => w2 * (r1 * r3)
  | _ => w3 * (r1 * r2)

-- ============================================================================
-- Section 6: Machine-Verified Concrete Certificates (K3 ⊔ 2K2 and K_2 ∨ K̄_3)
-- ============================================================================

def U_k3_2k2 (i k : Nat) : Int :=
  match i, k with
  | 0, 0 => 22 | 0, 1 => 0  | 0, 2 => 0
  | 1, 0 => 0  | 1, 1 => 18 | 1, 2 => 0
  | 2, 0 => 0  | 2, 1 => 0  | 2, 2 => 20
  | 3, 0 => 1  | 3, 1 => 9  | 3, 2 => 4
  | 4, 0 => 3  | 4, 1 => -3 | 4, 2 => 6
  | 5, 0 => 1  | 5, 1 => 9  | 5, 2 => -4
  | 6, 0 => 3  | 6, 1 => -3 | 6, 2 => -6
  | _, _ => 0

def isEdge_k3_2k2 (i j : Nat) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 3 && j == 4) || (i == 4 && j == 3) ||
  (i == 5 && j == 6) || (i == 6 && j == 5)

def A_exc (i j : Nat) : Int :=
  match i, j with
  | 0, 0 => 0  | 0, 1 => 1  | 0, 2 => 1  | 0, 3 => 1  | 0, 4 => 1
  | 1, 0 => 1  | 1, 1 => 0  | 1, 2 => 1  | 1, 3 => 1  | 1, 4 => 1
  | 2, 0 => 1  | 2, 1 => 1  | 2, 2 => -1 | 2, 3 => 0  | 2, 4 => 0
  | 3, 0 => 1  | 3, 1 => 1  | 3, 2 => 0  | 3, 3 => -1 | 3, 4 => 0
  | 4, 0 => 1  | 4, 1 => 1  | 4, 2 => 0  | 4, 3 => 0  | 4, 4 => -1
  | _, _ => 0

def A_exc_plus_I (i j : Nat) : Int := A_exc i j + delta i j
def A_exc_quad (i j : Nat) : Int := intSum 5 (fun t => A_exc i t * A_exc t j) - 7 * delta i j

end CriticalSparseQ2


