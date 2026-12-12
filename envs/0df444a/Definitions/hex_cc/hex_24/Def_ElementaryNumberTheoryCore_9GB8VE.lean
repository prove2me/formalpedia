-- Prove2me | Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE
-- name    : ElementaryNumberTheoryCore_9GB8VE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T05:49:04.983974+00:00
-- url     : https://prove2.me/theorems/cc242fd0-4866-58a3-9dce-38fd628a7b87
-- title:
--   Core Lean 4 Definitions for Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ElementaryNumberTheoryCore.lean` ([AIRR.SCIENCE record `ARR-2026-4TDCQEMJQ19GB8VE`](https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean (definitions)

/-!
# Elementary Number Theory Core: Standalone Lean 4.36.0 Formalization

Zero-import, self-contained formalization over `Nat`, `Int`, and exact rationals `RatQ`
supporting ARR-2026-4TDCQEMJQ19GB8VE v2.

Main universally quantified theorems proved with zero `sorry` and zero custom axioms:
* Theorem A (`central_binom_bounds`, `binom_middle_div_by_prime`, `central_binom_div_by_prime`,
  `erdos_primorial_lt_pow4`, `chebyshev_binom_lower_pow2`, `chebyshev_prime_count_lower_exp`):
  Central binomial bounds, prime divisibility of middle binomial coefficients, Erdős's 1932
  primorial bound `primorial n < 4^n` for all `n ≥ 1`, and Chebyshev's exact integer lower bound.
* Theorem B (`legendre_valuation`, `legendre_digit_sum`, `central_binom_padicVal_bound`):
  Legendre's exact `p`-adic valuation of `n!`, the base-`p` digit-sum identity
  `(p - 1) * ν_p(n!) + s_p(n) = n`, and the central-binomial prime-power ceiling `p^{ν_p(C(2n,n))} ≤ 2n`.
* Theorem C (`divisorSummatory_eq_sum_floor`, `dirichlet_hyperbola_additive`,
  `dirichlet_hyperbola_exact`):
  Dirichlet's exact non-asymptotic hyperbola identity `D(n) = 2 ∑_{k=1}^{⌊√n⌋} ⌊n/k⌋ - ⌊√n⌋²`.
* Theorem D (`sum_divisors_mobius`, `mobius_sq_indicator`, `squarefree_count_mobius_exact`,
  `half_int_inv_sq_telescope`, `convex_quadratic_endpoint_bound`,
  `euler_mascheroni_telescoping_bound`, `rational_log_mertens_dirichlet_bounds`,
  `lattice_tile_outer_sq`, `lattice_tile_inner_sq`):
  Exact Möbius inversion and squarefree counting identity, telescoping half-integer inverse-square
  tail bound, algebraic quadratic-endpoint inequality, Euler–Mascheroni telescoping remainder bound,
  rational logarithm/Mertens/Dirichlet bracket inequalities, and Gauss circle unit-tile enclosures.
-/

namespace Airr_9GB8VE

namespace ElementaryNumberTheoryCore

/-! ## Section 0: Core Init Helpers -/

/-! ## Section 1: Finite Sums, Products, Factorials, and Binomial Coefficients -/

def sumRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange f n + f n

def sum1To (f : Nat → Nat) (n : Nat) : Nat :=
  sumRange (fun k => f (k + 1)) n

def sumRangeInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumRangeInt f n + f n

def sum1ToInt (f : Nat → Int) (n : Nat) : Int :=
  sumRangeInt (fun k => f (k + 1)) n

def prodRange (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodRange f n * f n

def prod1To (f : Nat → Nat) (n : Nat) : Nat :=
  prodRange (fun k => f (k + 1)) n

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-! ## Section 2: Primality, Bézout's Identity, and Euclid's Lemma -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def hasDivisorIn (n : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | d, fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorIn n (d + 1) fuel

def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false else !(hasDivisorIn n 2 n)

/-! ## Section 3: Theorem A — Central Binomial Bounds & Erdős's Primorial Theorem -/

def primorial (n : Nat) : Nat :=
  prod1To (fun k => if isPrimeBool k then k else 1) n

def prodPrimesInRange (lo hi : Nat) : Nat :=
  prodRange (fun k => if isPrimeBool (lo + k + 1) then lo + k + 1 else 1) (hi - lo)

/-! ## Section 4: Theorem B — Legendre's Exact p-adic Factorial Valuation -/

def padicValNat (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p ∧ p ∣ (n + 1) then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) h.1
      1 + padicValNat p ((n + 1) / p)
    else 0

def legendreRec (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) h
      (n + 1) / p + legendreRec p ((n + 1) / p)
    else 0

def digitSum (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    if h : 2 ≤ p then
      have : (n + 1) / p < n + 1 := Nat.div_lt_self (Nat.succ_pos n) h
      (n + 1) % p + digitSum p ((n + 1) / p)
    else n + 1

def primeCount (n : Nat) : Nat :=
  sum1To (fun k => if isPrimeBool k then 1 else 0) n

/-! ## Section 5: Theorem C — Exact Non-Asymptotic Dirichlet Hyperbola Identity -/

def divisorCount (n : Nat) : Nat :=
  sum1To (fun d => if d ∣ n then 1 else 0) n

def divisorSummatory (n : Nat) : Nat :=
  sum1To divisorCount n

/-! ## Section 6: Theorem D — Exact Rationals, Telescoping, Möbius-Squarefree, and Gauss Circle -/

/-- Exact rational numbers `num / den` with positive denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def ofNat (n : Nat) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩
def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

def add (x y : RatQ) : RatQ :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def neg (x : RatQ) : RatQ :=
  ⟨-x.num, x.den, x.den_pos⟩

def sub (x y : RatQ) : RatQ := add x (neg y)

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def eqv (x y : RatQ) : Prop := x.num * y.den = y.num * x.den
def le (x y : RatQ) : Prop := x.num * y.den ≤ y.num * x.den
def lt (x y : RatQ) : Prop := x.num * y.den < y.num * x.den

instance : Add RatQ := ⟨add⟩
instance : Sub RatQ := ⟨sub⟩
instance : Neg RatQ := ⟨neg⟩
instance : Mul RatQ := ⟨mul⟩
instance : LE RatQ := ⟨le⟩
instance : LT RatQ := ⟨lt⟩

def sumRangeRat (f : Nat → RatQ) : Nat → RatQ
  | 0 => ofNat 0
  | n + 1 => sumRangeRat f n + f n

end RatQ

/-! ### Exact Möbius Function and Squarefree Counting Identity -/

def minPrimeFactorLoop (n : Nat) : Nat → Nat → Nat
  | _, 0 => n
  | d, fuel + 1 =>
    if d * d > n then n
    else if n % d == 0 then d
    else minPrimeFactorLoop n (d + 1) fuel

def minPrimeFactor (n : Nat) : Nat :=
  if n < 2 then 0 else minPrimeFactorLoop n 2 n

def mobius : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let p := minPrimeFactor (n + 2)
    if h : 2 ≤ p ∧ p ∣ (n + 2) then
      let q := (n + 2) / p
      if p ∣ q then 0
      else
        have : q < n + 2 := Nat.div_lt_self (Nat.succ_pos _) h.1
        Int.neg (mobius q)
    else 0

def isSquarefreeBool (n : Nat) : Bool :=
  if n == 0 then false else mobius n != 0

def squarefreeCount (N : Nat) : Nat :=
  sum1To (fun n => if isSquarefreeBool n then 1 else 0) N

/-- Square-root of the largest square dividing `n` (for `n ≥ 1`). -/
def sqPart : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let p := minPrimeFactor (n + 2)
    if h : 2 ≤ p ∧ p ∣ (n + 2) then
      let q := (n + 2) / p
      if p ∣ q then
        have : q / p < n + 2 := by
          have h1 : q < n + 2 := Nat.div_lt_self (Nat.succ_pos _) h.1
          have h2 : q / p ≤ q := Nat.div_le_self q p
          omega
        p * sqPart (q / p)
      else
        have : q < n + 2 := Nat.div_lt_self (Nat.succ_pos _) h.1
        sqPart q
    else 1

/-! ### Exact Gauss Circle Lattice Unit-Tile Enclosures (Squared Rational Form) -/

end ElementaryNumberTheoryCore

end Airr_9GB8VE


