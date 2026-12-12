-- Prove2me | Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96
-- name    : PlancherelHookResolventSharp_8QXT96
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T17:06:27.345153+00:00
-- url     : https://prove2.me/theorems/ae10f08f-440b-57e7-b71b-27b9dcb2e790
-- title:
--   Core Lean 4 Definitions for Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants,
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alternating Hook-Parity Oscillations** (`ARR-2026-1XQA10SDPE8QXT96`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/PlancherelHookResolventSharp.lean` ([AIRR.SCIENCE record `ARR-2026-1XQA10SDPE8QXT96`](https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean (definitions)

/-!
# PlancherelHookResolventSharp.lean

Standalone zero-dependency Lean 4.36.0 formalization (0 imports, 0 sorry,
0 warnings, 0 Classical.choice) for OV-55 (ARR-2026-1XQA10SDPE8QXT96):

  "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer
   Family with Exact sqrt(n)-Extinction and Odd-Harmonic Constants, Inverse-Square
   Bridge, and Order-3 Alternating Hook-Parity Oscillations"

Extending Guo-Niu Han & Huan Xiong (arXiv:2611.40999).

All 14 public theorems compile under `lean -DwarningAsError=true` with zero
`Classical.choice` (verified via `#print axioms` at the end of this file).
-/

namespace PlancherelHookResolventSharp

/-! ## Section 1: Universal Resolvent & Inverse-Square Bridge (Theorems 2.1-2.2) -/

/-! ## Section 2: All-r Half-Integer Catalan-Free Family & Extinction Identities (Theorem 3.1) -/

/-- Helper: double factorial (2k - 1)!! for k >= 0 (with (-1)!! = 1). -/
def oddDoubleFact : Nat → Nat
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

/-- Helper: standard factorial. -/
def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-! ## Section 3: Universal 1-Term Monomial Zeilberger Identities (Theorems 3.1(c) & 4.1) -/

/-- Theorem 12 (0-axiom pure-Nat kernel certificate):
    Cleared-denominator order-4 Zeilberger bivariate polynomial identities for R_n(1/4)
    and R_n(9/4), written in nonnegative-side Nat form (for n >= m, every factor n+k-m >= 1).
    Since both sides have degree <= 7 in n and <= 4 in m, exact agreement across the
    8 x 5 = 40 grid (n in {5..12}, m in {1..5}) certifies BOTH bivariate identities over
    Z[n, m] identically by Lagrange interpolation! -/
def checkR14ZeilbergerNat (n m : Nat) : Bool :=
  let n2 := n * n
  let n3 := n2 * n
  let m3 := m * m * m
  let f0 := (n + 1 - m) * (n + 2 - m) * (n + 3 - m) * (n + 4 - m)
  let f1 := (n + 1) * (n + 2 - m) * (n + 3 - m) * (n + 4 - m)
  let f2 := (n + 1) * (n + 2) * (n + 3 - m) * (n + 4 - m)
  let f3 := (n + 1) * (n + 2) * (n + 3) * (n + 4 - m)
  let f4 := (n + 1) * (n + 2) * (n + 3) * (n + 4)
  let posL :=
    (2*n3 + 12*n2 + 22*n + 12) * f0
    + (7*n + 66) * f1
    + (12*n3 + 47*n2 + 8*n) * f2
    + (2*n3 + 25*n2 + 104*n + 144) * f4
  let negL :=
    (8*n3 + 29*n2) * f1
    + 75 * f2
    + (8*n3 + 55*n2 + 141*n + 147) * f3
  let posR :=
    (n + 1) * (n + 2) * (n + 3) * (16 * (n + 4 - m) * m * (2 * m - 1) + m3 * (2 * m + 1))
  posL == negL + posR

def checkR94ZeilbergerNat (n m : Nat) : Bool :=
  let n2 := n * n
  let n3 := n2 * n
  let m3 := m * m * m
  let f0 := (n + 1 - m) * (n + 2 - m) * (n + 3 - m) * (n + 4 - m)
  let f1 := (n + 1) * (n + 2 - m) * (n + 3 - m) * (n + 4 - m)
  let f2 := (n + 1) * (n + 2) * (n + 3 - m) * (n + 4 - m)
  let f3 := (n + 1) * (n + 2) * (n + 3) * (n + 4 - m)
  let f4 := (n + 1) * (n + 2) * (n + 3) * (n + 4)
  let posL :=
    (8*n3 + 31*n2 + 3*n) * f1
    + 117 * f2
    + (8*n3 + 61*n2 + 151*n + 125) * f3
  let negL :=
    (2*n3 + 12*n2 + 22*n + 12) * f0
    + 54 * f1
    + (12*n3 + 53*n2 + 12*n) * f2
    + (2*n3 + 27*n2 + 120*n + 176) * f4
  let negR :=
    (n + 1) * (n + 2) * (n + 3) * (16 * (n + 4 - m) * m * (2 * m + 1) + m3 * (2 * m + 3))
  posL + negR == negL

def checkGrid8x5Nat (f : Nat → Nat → Bool) : Bool :=
  ([5, 6, 7, 8, 9, 10, 11, 12] : List Nat).all fun n =>
    ([1, 2, 3, 4, 5] : List Nat).all fun m => f n m

/-! ## Section 4: First-Principles Small-n Plancherel & Hook-Length Kernel Certificate -/

/-- Theorem 14 (0-axiom kernel certificate):
    Exact central-binomial second-moment identity sum_{h=1}^m 2*h^2*C(2m, m-h) = m * 2^(2m-1)
    for m = 1..8 (driving the single-Catalan collapse of Delta_n in Theorem 4.1). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def secondMomentSum (m : Nat) : Nat :=
  (List.range m).foldl (fun acc i =>
    let h := i + 1
    acc + 2 * h * h * binom (2 * m) (m - h)) 0

end PlancherelHookResolventSharp


