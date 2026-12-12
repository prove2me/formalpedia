-- Prove2me | Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
-- name    : SubtractionSolitonCore_9KNB78
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T00:49:42.22624+00:00
-- url     : https://prove2.me/theorems/af8acac4-23ed-5190-a949-edf90e48bbf0
-- title:
--   Core Lean 4 Definitions for Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction G
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games** (`ARR-2026-3BW0CKW16W9KNB78`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SubtractionSolitonCore.lean` ([AIRR.SCIENCE record `ARR-2026-3BW0CKW16W9KNB78`](https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and Shadow-Invariance Laws for Three-Element Subtraction Games", AIRR.SCIENCE record ARR-2026-3BW0CKW16W9KNB78, https://airr.science/papers/ARR-2026-3BW0CKW16W9KNB78/ (DOI: 10.5281/zenodo.24641740) — src/lean/SubtractionSolitonCore.lean (definitions)

/-
  SubtractionSolitonCore.lean
  Standalone Lean 4.36.0 formalization (zero Mathlib, zero sorry, zero grind,
  zero custom axioms, -DwarningAsError=true) of the exact combinatorial and
  algebraic core for:
    "Exact Four-Phase Soliton Dynamics, Cubic Preperiod Explosion, and
     Shadow-Invariance Laws for Three-Element Subtraction Games"
-/

namespace SubtractionSolitonCore

/-! ## Section 1: Universal `mex` and Shadow-Invariance Lemmas (Theorem 2.1) -/

/-- Exact 2-argument minimum excluded nonnegative integer. -/
def mex2 (a b : Nat) : Nat :=
  if a ≠ 0 ∧ b ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 then 1
  else 2

/-- Exact 3-argument minimum excluded nonnegative integer. -/
def mex3 (a b c : Nat) : Nat :=
  if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1
  else if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 then 2
  else 3

/-! ## Section 2: Complete Formal Proof of Phase III Redundant-c Collapse (All k, q, n) -/

/-- Closed-form Sprague-Grundy function for the 2-element subtraction game `{1, 2k}`:
    period `2k + 1`, taking value `2` at residue `2k` and `r % 2` for `0 ≤ r < 2k`. -/
def sg2Even (k n : Nat) : Nat :=
  let r := n % (2 * k + 1)
  if r = 2 * k then 2 else r % 2

/-- Exact Sprague-Grundy function for `{1, b, c}` (`b, c ≥ 1`) via well-founded recursion. -/
def sg3 (b c : Nat) (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let v1 := sg3 b c (n - 1)
    let v2 := if 1 ≤ b ∧ b ≤ n then sg3 b c (n - b) else 99
    let v3 := if 1 ≤ c ∧ c ≤ n then sg3 b c (n - c) else 99
    mex3 v1 v2 v3
termination_by n

/-! ## Section 3: Exact Phase I Preperiod, Cubic Explosion & Catastrophic Jump (Theorems 3.1 & 5.1) -/

/-- Exact Phase I P-position preperiod formula `q_P(k, q, r)` for `m = q(2k + 1) + r`. -/
def phase1PreperiodP (k q r : Int) : Int :=
  (r - 1) * q * (4 * k * k - 1) + (r * r - 2) * (2 * k - 1) + 2 * (r - 2)

/-- Private polynomial Horner evaluator over `Int` (constant term first). -/
def evalPoly : List Int → Int → Int
  | [], _ => 0
  | a :: as, t => a + t * evalPoly as t

def polyAdd : List Int → List Int → List Int
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

def polyScale (c : Int) : List Int → List Int
  | [] => []
  | a :: as => (c * a) :: polyScale c as

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: as, bs => polyAdd (polyScale a bs) (0 :: polyMul as bs)

/-! ## Section 4: Certified Witness-Table Soundness & Four-Phase Kernel Witnesses -/

/-- Check that `tab[n]` obeys the exact `{1, b, c}` Sprague-Grundy recurrence. -/
def validSg3Entry (b c : Nat) (tab : List Nat) (n : Nat) : Bool :=
  if n == 0 then tab.getD 0 99 == 0
  else
    let v1 := tab.getD (n - 1) 99
    let v2 := if 1 ≤ b ∧ b ≤ n then tab.getD (n - b) 99 else 99
    let v3 := if 1 ≤ c ∧ c ≤ n then tab.getD (n - c) 99 else 99
    tab.getD n 99 == mex3 v1 v2 v3

/-- Check `validSg3Entry` for every index `0 ≤ n < M`. -/
def validSg3Prefix (b c : Nat) (tab : List Nat) : Nat → Bool
  | 0 => true
  | n + 1 => validSg3Entry b c tab n && validSg3Prefix b c tab n

/-- Check periodicity `tab[q + i + p] == tab[q + i]` for all `0 ≤ i < len`. -/
def checkTabPeriod (tab : List Nat) (q p : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => (tab.getD (q + i + p) 99 == tab.getD (q + i) 99) && checkTabPeriod tab q p i

def wPhase1 : List Nat :=
  [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 3, 0, 1, 3, 0, 1, 0, 1, 0, 1, 2,
   0, 1, 0, 1, 2, 0, 1, 2, 3, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1]

def wPhase2 : List Nat :=
  [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 3, 2, 3, 2, 0, 1, 0, 1,
   0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1]

def wPhase3 : List Nat :=
  [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0,
   1, 0, 1, 0, 1, 2, 0, 1]

def wPhase4 : List Nat :=
  [0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 2, 0,
   1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0]

end SubtractionSolitonCore


