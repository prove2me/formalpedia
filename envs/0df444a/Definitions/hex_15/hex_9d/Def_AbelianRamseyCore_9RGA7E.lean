-- Prove2me | Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E
-- name    : AbelianRamseyCore_9RGA7E
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T19:17:14.73132+00:00
-- url     : https://prove2.me/theorems/159dd6dc-842e-5a4c-86f6-85a5baa22b2c
-- title:
--   Core Lean 4 Definitions for Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, M
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime Cubic Separation** (`ARR-2026-13X6JRZ7N49RGA7E`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/AbelianRamseyCore.lean` ([AIRR.SCIENCE record `ARR-2026-13X6JRZ7N49RGA7E`](https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean (definitions)

/-
  AbelianRamseyCore.lean — Standalone Mathlib-free Lean 4.36.0 Formalization
  Frontier F14: Abelian Power-Anti-Power Ramsey Thresholds, Christoffel Rigidity,
  Mirror-Christoffel Non-Balanced Words, Multi-Letter Linear Collapse, and Prime Cubic Separation.
  Zero sorry, zero grind, zero custom axioms, -DwarningAsError=true.
-/

namespace AbelianRamsey

/-! ## Section 1: Foundational Definitions for Prefix Sums, Balance, and Abelian Patterns -/

/-- A binary prefix-sum function `S : Nat → Nat` has unit steps `S (t + 1) - S t ∈ {0, 1}`. -/
def IsBinaryPrefix (S : Nat → Nat) : Prop :=
  S 0 = 0 ∧ ∀ t, S (t + 1) = S t ∨ S (t + 1) = S t + 1

/-- Weight of the length-`m` block starting at index `i`. -/
def blockWt (S : Nat → Nat) (i m : Nat) : Nat :=
  S (i + m) - S i

/-- `S` is `C`-balanced on length `n` if every two factors of the same length `m` have
    weights differing by at most `C`. -/
def IsCBalanced (S : Nat → Nat) (n C : Nat) : Prop :=
  ∀ m i j, 1 ≤ m → i + m ≤ n → j + m ≤ n →
    blockWt S i m ≤ blockWt S j m + C

/-- `S` contains an abelian `r`-power within length `n` (some `m ≥ 1` and `i` with
    `i + r * m ≤ n` where all `r` consecutive `m`-blocks have equal weight). -/
def HasAbPower (S : Nat → Nat) (n r : Nat) : Prop :=
  ∃ m i d, 1 ≤ m ∧ i + r * m ≤ n ∧
    ∀ j, j < r → blockWt S (i + j * m) m = d

/-- `S` contains an abelian `3`-anti-power within length `n`. -/
def HasAbAntiPower3 (S : Nat → Nat) (n : Nat) : Prop :=
  ∃ m i, 1 ≤ m ∧ i + 3 * m ≤ n ∧
    blockWt S i m ≠ blockWt S (i + m) m ∧
    blockWt S (i + m) m ≠ blockWt S (i + 2 * m) m ∧
    blockWt S i m ≠ blockWt S (i + 2 * m) m

/-! ## Section 2: General Pigeonhole Principle and Theorem 3.3 (Exact 1-Balanced Ramsey Law) -/

/-- Weight of a list of Booleans (counting `true` = `1`). -/
def listWt (u : List Bool) : Nat :=
  u.foldl (fun acc b => acc + if b then 1 else 0) 0

/-- Contiguous factor predicate on `List Bool`. -/
def IsFactor (v w : List Bool) : Prop :=
  ∃ p q, w = p ++ v ++ q

/-! ## Section 3: Christoffel Lower Bound (Theorem 3.3 Converse) -/

/-- Shifted Christoffel prefix sum of slope `p / r` and phase `c`. -/
def christoffelS (r p c t : Nat) : Nat :=
  (t * p + c) / r - c / r

/-! ## Section 4: Theorem 4.2 — Mirror-Christoffel Non-1-Balanced Abelian-3-Anti-Power-Free Family -/

/-- Mirror-Christoffel prefix sum `S_V(t) = ⌊t*p/h⌋ - 1_{t ≡ h (mod 2h)}`. -/
def mirrorS (h p t : Nat) : Nat :=
  (t * p) / h - if t % (2 * h) = h then 1 else 0

/-! ## Section 5: Theorem 5.1 — Multi-Letter Linear Collapse & Sporadic Ternary Exception -/

/-- **Theorem 5.1 (Right-Boundary Wall):**
    For EVERY symbol `x : Nat`, the 6-letter word `[2, 2, 1, 1, 0, x]` has pairwise distinct
    Parikh vectors on its 3 consecutive length-2 blocks `22 | 11 | 0x`. -/
def parikh2 (a b s : Nat) : Nat :=
  (if a = s then 1 else 0) + (if b = s then 1 else 0)

/-- Fast binary ab-3-ap checker on `List Nat`. -/
def hasAp3List (w : List Nat) : Bool :=
  let n := w.length
  let pref := w.foldl (fun acc x => acc ++ [acc.getLast! + x]) [0]
  (List.range (n / 3)).any fun m0 =>
    let m := m0 + 1
    (List.range (n - 3 * m + 1)).any fun i =>
      let a := pref[i + m]! - pref[i]!
      let b := pref[i + 2 * m]! - pref[i + m]!
      let c := pref[i + 3 * m]! - pref[i + 2 * m]!
      a != b && b != c && a != c

/-- General `q`-ary checker for abelian `r`-powers and abelian `k`-anti-powers on `List Nat`. -/
def parikhVec (q : Nat) (blk : List Nat) : List Nat :=
  (List.range q).map fun c => blk.count c

def hasAbPowerQ (q r : Nat) (w : List Nat) : Bool :=
  let n := w.length
  (List.range (n / r)).any fun m0 =>
    let m := m0 + 1
    (List.range (n - r * m + 1)).any fun i =>
      let base := parikhVec q ((w.drop i).take m)
      (List.range r).all fun j =>
        parikhVec q ((w.drop (i + j * m)).take m) == base

def hasAbAntiPowerQ (q k : Nat) (w : List Nat) : Bool :=
  let n := w.length
  (List.range (n / k)).any fun m0 =>
    let m := m0 + 1
    (List.range (n - k * m + 1)).any fun i =>
      let blks := (List.range k).map fun j => parikhVec q ((w.drop (i + j * m)).take m)
      blks.Nodup

/-- Exhaustive finite base-case checker for the backward equation `P(3m-1) - 2P(2m-1) + P(m-1) = 0`
    + binary ab-3-ap-freeness up to length `14` (starting with `1`). -/
def checkBackwardStep (u : List Nat) : Bool :=
  let n := u.length
  let pref := u.foldl (fun acc x => acc ++ [acc.getLast! + x]) [0]
  let okEq :=
    if (n + 1) % 3 == 0 then
      let m := (n + 1) / 3
      pref[3 * m - 1]! + pref[m - 1]! == 2 * pref[2 * m - 1]!
    else true
  let okAp := !((List.range (n / 3)).any fun m0 =>
    let m := m0 + 1
    let a := pref[n]! - pref[n - m]!
    let b := pref[n - m]! - pref[n - 2 * m]!
    let c := pref[n - 2 * m]! - pref[n - 3 * m]!
    a != b && b != c && a != c)
  okEq && okAp

def enumBackward : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | k + 1 =>
    (enumBackward k).flatMap fun u =>
      [u ++ [0], u ++ [1]].filter checkBackwardStep

/-! ## Section 6: Theorem 6.3 — Prime Cubic Separation for 2-Balanced & Abelian-4-Anti-Power-Free Words -/

/-- Primality interface via existence of multiplicative inverses modulo `p`. -/
def HasModInv (p : Nat) : Prop :=
  5 ≤ p ∧ p % 2 = 1 ∧ ∀ a, 1 ≤ a → a < p → ∃ b, 1 ≤ b ∧ b < p ∧ (a * b) % p = 1

/-- Exact periodic prefix-sum function `UrS r t` for `U_r = (0^{r-1} 1)^{r-1} 0^{r-3} 1 1`. -/
def UrS (r t : Nat) : Nat :=
  (t / ((r - 1) * (r + 1))) * (r + 1) +
    if t % ((r - 1) * (r + 1)) < (r - 1) * r then
      (t % ((r - 1) * (r + 1))) / r
    else if t % ((r - 1) * (r + 1)) = (r - 1) * (r + 1) - 1 then
      r
    else
      r - 1

/-- Fast certificate checker for `W_4` (length `59`, `p = 5`): 2-balanced and avoids abelian 4-powers. -/
def checkAllNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => p k && checkAllNat k p

def checkWrFast (r : Nat) : Bool :=
  let P := (r - 1) * (r + 1)
  let n := r * P - 1
  let noPow := checkAllNat (P - 1) fun m0 =>
    let m := m0 + 1
    let lim := min P (n - r * m + 1)
    checkAllNat lim fun i =>
      let base := UrS r (i + m) - UrS r i
      !(checkAllNat r fun j => UrS r (i + (j + 1) * m) - UrS r (i + j * m) == base)
  let twoBal := checkAllNat (P - 1) fun m0 =>
    let m := m0 + 1
    checkAllNat P fun i =>
      checkAllNat P fun j =>
        (UrS r (i + m) - UrS r i) ≤ (UrS r (j + m) - UrS r j) + 2
  noPow && twoBal

end AbelianRamsey


