-- Prove2me | Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE
-- name    : TransitiveTournamentPGST_9MTVAE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T03:16:29.314616+00:00
-- url     : https://prove2.me/theorems/bbe81ed3-f5dd-5c69-bc54-90a25c4dc27b
-- title:
--   Core Lean 4 Definitions for Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments** (`ARR-2026-16KFYS68269MTVAE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/TransitiveTournamentPGST.lean` ([AIRR.SCIENCE record `ARR-2026-16KFYS68269MTVAE`](https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean (definitions)

/-
  TransitiveTournamentPGST.lean
  Standalone Lean 4.36.0 formalization (zero external dependencies, zero sorry)
  for:
    "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of
     Pretty Good State Transfer on Transitive Tournaments"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT
-/

namespace TransitiveTournamentPGST

/-- Exact divisibility predicate for the Euler cotangent phase obstruction:
    2n | q * (q - 1) * d. -/
def eulerDivisible (n q d : Nat) : Prop :=
  (2 * n) ∣ (q * (q - 1) * d)

/-- Arithmetic PGST subgroup order L(n) given the list of odd prime factors of n. -/
def listGcd : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.gcd x (listGcd xs)

def pgstOrderFromOddPrimes (n : Nat) (oddPrimes : List Nat) : Nat :=
  Nat.gcd n (listGcd (oddPrimes.map (fun q => q * (q - 1) / 2)))

-- ============================================================================
-- SECTION 1: Negacyclic Shift Commutation and Signed-Toeplitz Algebra (Thm 2.1)
-- ============================================================================

/-- Entry of the skew-adjacency matrix S_{TT_n}: +1 if i < j, -1 if i > j, 0 if i = j. -/
def sTT (i j : Nat) : Int :=
  if i < j then 1 else if j < i then -1 else 0

/-- Signed negacyclic shift C_- acting on index i mod n:
    (C_-)_{i, j} = +1 if i = j + 1, -1 if i = 0 and j = n - 1, else 0. -/
def cMinus (n i j : Nat) : Int :=
  if i = j + 1 then 1
  else if i = 0 && j + 1 = n then -1
  else 0

-- ============================================================================
-- SECTION 2: Exact Switching Equivalence TT_3 ~ -C_3 (Theorem 2.2)
-- ============================================================================

/-- Diagonal gauge sign d(i) = (-1)^i for TT_3. -/
def gauge3 (i : Nat) : Int :=
  if i % 2 = 0 then 1 else -1

/-- Skew-adjacency matrix of the directed 3-cycle C_3 (0->1->2->0). -/
def sCycle3 (i j : Nat) : Int :=
  if (i = 0 && j = 1) || (i = 1 && j = 2) || (i = 2 && j = 0) then 1
  else if (i = 1 && j = 0) || (i = 2 && j = 1) || (i = 0 && j = 2) then -1
  else 0

/-- Minimal polynomial identity for S_{TT_3}: S^3 = -3 S (checked on all 3x3 entries). -/
def matMul3 (A B : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int :=
  A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

def sTT3 (i j : Fin 3) : Int := sTT i.val j.val
def cMinus3 (i j : Fin 3) : Int := cMinus 3 i.val j.val
def cMinus3T (i j : Fin 3) : Int := cMinus 3 j.val i.val

-- ============================================================================
-- SECTION 3: Euler Unimodularity Key Lemmas for Even Orders (Theorem 3.1)
-- ============================================================================

-- ============================================================================
-- SECTION 4: Odd-to-Even Lifting Reduction (Theorem 3.2 Sufficiency for Odd n)
-- ============================================================================

/-- Odd-to-even shift lifting map: given odd n and any d,
    define d' = d / 2 if d is even, else (d + n) / 2.
    Then 2 * d' = d (if d even) or d + n (if d odd). -/
def oddLiftHalf (n d : Nat) : Nat :=
  if d % 2 = 0 then d / 2 else (d + n) / 2

-- ============================================================================
-- SECTION 5: Exact Classification Theorems for L(n) (Theorem 3.2 Corollaries)
-- ============================================================================

-- ============================================================================
-- SECTION 6: Quantitative Gap & Paley/DRT Symmetry-Transport Inversion (Thm 4.1, 5.1)
-- ============================================================================

end TransitiveTournamentPGST


