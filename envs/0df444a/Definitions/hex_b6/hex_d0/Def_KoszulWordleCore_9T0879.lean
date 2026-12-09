-- Prove2me | Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879
-- name    : KoszulWordleCore_9T0879
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T08:07:34.949332+00:00
-- url     : https://prove2.me/theorems/b6d008d7-3129-54e4-8e57-be3fbe75194d
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimens
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates** (`ARR-2026-0AP007VWQM9T0879`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/KoszulWordleCore.lean` ([AIRR.SCIENCE record `ARR-2026-0AP007VWQM9T0879`](https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Koszul Complex Exactness, Max-Degree Filtration, and Multicolor Permutation Wordle Dimension-Count Certificates", AIRR.SCIENCE record ARR-2026-0AP007VWQM9T0879, https://airr.science/papers/ARR-2026-0AP007VWQM9T0879/ (DOI: 10.5281/zenodo.24648894) â€” lean/KoszulWordleCore.lean (definitions)

/-
  ARR-2026-0AP007VWQM9T0879 v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Koszul Complex d^2 = 0 (Grades 2 & 3), Universal Exact-Chain Euler Telescoping
  for Arbitrary Length L, Universal Eulerian-Number Row Sum = n!, and Farkas Dual Obstruction.
-/

namespace KoszulWordleCore

/-! ## Section 1: Universal Grade-2 and Grade-3 Koszul Differential d^2 = 0 -/

/-! ## Section 2: Universal Arbitrary-Length Exact-Chain Euler-Characteristic Telescoping -/

def altSign (k : Nat) : Int := if k % 2 = 0 then 1 else -1

def altSumTo : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => altSumTo n f + altSign (n + 1) * f (n + 1)

/-! ## Section 3: Universal Eulerian-Number Row Sum = n! for ALL n : Nat -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Eulerian number A(n, k) counting permutations of {1..n} with k ascents (for n >= 1, 0 <= k < n;
    extended with A(0, 0) = 1, A(0, k+1) = 0 and A(n, k) = 0 for k >= n). -/
def eulerian : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 =>
      if k + 1 ≤ n then
        (k + 2) * eulerian n (k + 1) + (n - k) * eulerian n k
      else 0

def sumNatTo : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | m + 1, f => sumNatTo m f + f (m + 1)

/-! ## Section 4: Universal Exact-Z Farkas Dual Obstruction to Linear Image Membership -/

def sumFinInt : {m : Nat} → (Fin m → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFinInt (fun i => f i.castSucc) + f (Fin.last _)

end KoszulWordleCore


