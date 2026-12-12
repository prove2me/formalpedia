-- Prove2me | Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
-- name    : ImmanantMatching_9Z9V4G
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T23:49:03.769263+00:00
-- url     : https://prove2.me/theorems/570fa155-be3d-552a-b6d2-4afe64598dbe
-- title:
--   Core Lean 4 Definitions for Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching P
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ImmanantMatching.lean` ([AIRR.SCIENCE record `ARR-2026-53120VGD659Z9V4G`](https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean (definitions)

/-
  ImmanantMatching.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, core axioms only)
  for:
    "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase
     Transitions for Signed-Averaged Immanant Matching Polynomials"

  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT
-/

namespace ImmanantMatching

/-! ## 1. Core Staircase-Plus-Vertical-Tail Index & Parity Arithmetic -/

/-- Size of the 2-core staircase δ_s = (s, s-1, ..., 1): c(s) = s(s+1)/2. -/
def coreSize (s : Nat) : Nat := s * (s + 1) / 2

/-- Total size n(s, w) = c(s) + 2w of λ_{s, w} = (s, s-1, ..., 2, 1^{1+2w}). -/
def stSize (s w : Nat) : Nat := coreSize s + 2 * w

/-- Maximum matching size m(s, w) = ⌊n(s, w) / 2⌋. -/
def stMatch (s w : Nat) : Nat := stSize s w / 2

/-- Doubled secondary denominator 2 b_2(s, w):
    b_2 = n/2 if n is odd (so m = (n-1)/2), and b_2 = (n-1)/2 if n is even (so m = n/2).
    In both cases, 2 m + 2 b_2 = 2 n - 1, so 2 b_2 = 2 n - 1 - 2 m. -/
def twoB2 (s w : Nat) : Nat := 2 * stSize s w - 1 - 2 * stMatch s w

/-- Exact Jacobi / Rolle excess index r(s) = ⌊(s - 1)(s - 2) / 4⌋ (0 for s = 0). -/
def jacobiIndex (s : Nat) : Nat :=
  match s with
  | 0 => 0
  | s' + 1 => s' * (s' - 1) / 4

/-! ## 2. Exact Inductive Column-1 Hook-Length Telescoping for λ_{s, w} -/

/-- Product of the top `s` column-1 hook lengths of λ_{s, w}: ∏_{i=1}^s (2w + 2i - 1). -/
def col1TopProd : Nat → Nat → Nat
  | 0, _ => 1
  | s + 1, w => col1TopProd s w * (2 * w + 2 * s + 1)

/-- Product of the bottom `2w` tail column-1 hook lengths of λ_{s, w}: (2w)!. -/
def col1TailProd : Nat → Nat
  | 0 => 1
  | w + 1 => col1TailProd w * (2 * w + 1) * (2 * w + 2)

/-- Full product of all `s + 2w` column-1 hook lengths of λ_{s, w}. -/
def col1HookProd (s w : Nat) : Nat := col1TopProd s w * col1TailProd w

/-- Exact product of falling factorials along k steps. -/
def ffInt (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ffInt a k * (a - k)

/-- Exact doubled-parameter falling factorial for half-integers: ∏_{j=0}^{k-1} (a - 2j). -/
def ffStep2 (a : Int) : Nat → Int
  | 0 => 1
  | k + 1 => ffStep2 a k * (a - 2 * k)

/-- Exact content sum of λ_{s, w}: -C_1(λ_{s, w}) = w(2w + 2s - 1). -/
def negC1Staircase (s : Nat) : Nat → Int
  | 0 => 0
  | w + 1 => negC1Staircase s w + (2 * (s : Int) + 4 * (w : Int) + 1)

/-! ## 3. Exact 2-Quotient Converse Theorems for s ∈ {0, 1, 2, 3} (ALL w ≥ 0) -/

/-- Doubled content sum 2 C_1(ν) computed column-by-column from column lengths `cols`. -/
def twoC1Cols (j : Nat) : List Nat → Int
  | [] => 0
  | c :: rest => (2 * (j : Int) * (c : Int) - (c : Int) * ((c : Int) - 1)) + twoC1Cols (j + 1) rest

/-- Total number of boxes from column lengths. -/
def sumCols : List Nat → Nat
  | [] => 0
  | c :: rest => c + sumCols rest

/-! ## 4. Exact All-s Weight-2 Converse Theorems (w_2(λ) = 2, ALL s ≥ 1) -/

/-! ## 5. Exact Krawchouk Polynomial Identities & Sharp Hook Phase Transitions -/

def kraw1 (N k : Int) : Int := N - 2 * k
def kraw2Scaled (N k : Int) : Int := (N - 2 * k) ^ 2 - N
def kraw3Scaled (N k : Int) : Int := (N - 2 * k) * ((N - 2 * k) ^ 2 - 3 * N + 2)

/-! ## 6. Exact Two-Column (2, 2, 1^{n-4}) Complex-Root Obstruction Theorems -/

def twoColNum (n k : Int) : Int := (n - 2 * k - 2) ^ 2 + (n - 4)

/-! ## 7. Exact Universal Content Formulas (Frobenius / Jucys–Murphy) -/

end ImmanantMatching


