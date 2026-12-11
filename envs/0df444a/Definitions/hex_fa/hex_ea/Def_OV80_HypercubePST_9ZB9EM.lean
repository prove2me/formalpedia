-- Prove2me | Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
-- name    : OV80_HypercubePST_9ZB9EM
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T13:12:08.236794+00:00
-- url     : https://prove2.me/theorems/faea6c17-c99c-5d6b-afe7-88251f0d9621
-- title:
--   Core Lean 4 Definitions for 2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Tran
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs** (`ARR-2026-64PSGFC54F9ZB9EM`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OV80_HypercubePST.lean` ([AIRR.SCIENCE record `ARR-2026-64PSGFC54F9ZB9EM`](https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs", AIRR.SCIENCE record ARR-2026-64PSGFC54F9ZB9EM, https://airr.science/papers/ARR-2026-64PSGFC54F9ZB9EM/ — lean/OV80_HypercubePST.lean (definitions)

/-!
# OV-80 Standalone Lean 4.36.0 Verification Kernel
Paper: "2-Adic Binomial Inversion, Universal Dimension Sieves, and Exponential
Quantum Speedup Separation for Perfect State Transfer on Distance-D Hypercube Graphs"
ARR ID: ARR-2026-64PSGFC54F9ZB9EM

Zero external imports, zero `sorry`, zero custom axioms.
Every theorem below is verified by the Lean 4.36.0 kernel under `-DwarningAsError=true`,
and its exact axiom footprint (empty `[]`, `[propext, Quot.sound]`, or standard
`[propext, Classical.choice, Quot.sound]`) is recorded verbatim in `data/lean_axioms_audit.txt`.
-/

namespace OV80

/-- Standard binomial coefficient `C(n, k)` on `Nat`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Exact 2-adic valuation `v2(n)` for `n : Nat` (returning `0` at `n = 0`). -/
def v2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0
    else if n % 2 == 0 then 1 + v2Aux fuel (n / 2)
    else 0

def v2 (n : Nat) : Nat := v2Aux n n

/-- Exact binary popcount `s2(n)` with logarithmic fuel `Nat.log2 n + 2`. -/
def s2Aux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n =>
    if n == 0 then 0
    else (n % 2) + s2Aux fuel (n / 2)

def s2 (n : Nat) : Nat := s2Aux (Nat.log2 n + 2) n

/-- Cumulative Pascal row sum `sum_{i=0}^k C(n, i)`. -/
def binomSumTo (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => binomSumTo n k + binom n (k + 1)

/-- Even-index and odd-index cumulative Pascal row sums on `Nat`. -/
def evenBinomSumTo (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => evenBinomSumTo n k + (if (k + 1) % 2 == 0 then binom n (k + 1) else 0)

def oddBinomSumTo (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddBinomSumTo n k + (if (k + 1) % 2 == 1 then binom n (k + 1) else 0)

/-- Pure `Nat` positive/negative split of `K_r(k; n)` and `deltaInversion(r, k, n)`. -/
def krawtchoukSplit (r k n : Nat) : Nat × Nat :=
  let rec go (j pos neg : Nat) : Nat × Nat :=
    match j with
    | 0 =>
      let t := if r ≤ n - k then binom (n - k) r else 0
      (pos + t, neg)
    | j' + 1 =>
      let t :=
        if j' + 1 ≤ r && r - (j' + 1) ≤ n - k then
          binom k (j' + 1) * binom (n - k) (r - (j' + 1))
        else 0
      if (j' + 1) % 2 == 0 then go j' (pos + t) neg
      else go j' pos (neg + t)
  go (Nat.min r k) 0 0

def deltaInvSplit (r k n : Nat) : Nat × Nat :=
  let rec go (j pos neg : Nat) : Nat × Nat :=
    match j with
    | 0 => (pos, neg)
    | j' + 1 =>
      let t := (2 ^ (j' + 1)) * binom k (j' + 1) * binom (n - (j' + 1)) (r - (j' + 1))
      if j' % 2 == 0 then go j' (pos + t) neg
      else go j' pos (neg + t)
  go (Nat.min k r) 0 0

def checkKrawtchoukInversionRange (nMax : Nat) : Bool :=
  (List.range (nMax + 1)).all fun n =>
    if n < 2 then true
    else
      (List.range n).all fun r0 =>
        let r := r0 + 1
        (List.range n).all fun k0 =>
          let k := k0 + 1
          let (kp, kn) := krawtchoukSplit r k n
          let (dp, dn) := deltaInvSplit r k n
          -- C(n, r) - (kp - kn) = dp - dn  <=>  C(n, r) + kn + dn = kp + dp
          (binom n r + kn + dn) == (kp + dp)

/-- Sieve predicate defining `U_half` (Theorem 4.1(b)):
`M ≥ 1` avoids `m (mod 2^(2m + v2(m)))` for every `1 ≤ m < M`. -/
def InUHalf (M : Nat) : Prop :=
  M ≥ 1 ∧ ∀ m : Nat, 1 ≤ m → m < M → ¬ (2 ^ (2 * m + v2 m) ∣ (M - m))

/-- Sieve exponent `e(m) = 2m + v2(m)`. -/
def sieveExp (m : Nat) : Nat := 2 * m + v2 m

/-- Direct executable verification of the single-distance ceiling family for `L = 2..14`:
checks `v2(C(n-1, r-1)) = L - 1` (so `t = L`) and `v2(C(n-1, k)) - v2(C(r-1, k)) < k`
for all `1 ≤ k ≤ L` via Legendre's `s2` formula. -/
def v2Comb (a b : Nat) : Nat :=
  s2 b + s2 (a - b) - s2 a

def checkCeilingFamily (L : Nat) : Bool :=
  let a := Nat.log2 (L + 1) + 1
  let n := 2 ^ L + 2 ^ a - 2
  let r := 2 ^ a - 1
  let tOk := (1 + v2Comb (n - 1) (r - 1)) == L
  let pstOk := (List.range L).all fun k0 =>
    let k := k0 + 1
    v2Comb (n - 1) k < k + v2Comb (r - 1) k
  tOk && pstOk

end OV80


