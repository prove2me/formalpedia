-- Prove2me | Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
-- name    : DerandSunflowerSharp_8DCR4W
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T07:56:43.778392+00:00
-- url     : https://prove2.me/theorems/cb6cb4eb-37fe-5b52-a7a5-c266cab96273
-- title:
--   Core Lean 4 Definitions for Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derandomized Sunflowers** (`ARR-2026-4AFZZAA4FM8DCR4W`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/DerandSunflowerSharp.lean` ([AIRR.SCIENCE record `ARR-2026-4AFZZAA4FM8DCR4W`](https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Method-of-Moments Impossibility Barriers, Multinomial-Cayley Partition Bounds, Dual-Code Lower Bounds, and Unified Even/Odd Pure-Q Krawtchouk Dual-LP for Derand", AIRR.SCIENCE record ARR-2026-4AFZZAA4FM8DCR4W, https://airr.science/papers/ARR-2026-4AFZZAA4FM8DCR4W/ (DOI: 10.5281/zenodo.24731829) — lean/DerandSunflowerSharp.lean (definitions)

/-
  DerandSunflowerSharp.lean
  Standalone zero-dependency Lean 4.36.0 formalization for ARR-2026-4AFZZAA4FM8DCR4W v2:
    1. Exact Rational Arithmetic (`RatQ`), Linear & Quadratic Integer Bernoulli Bounds
       (`nat_bernoulli_lower`, `nat_bernoulli_quad_lower`), and Sharper Method-of-Moments
       Impossibility Barriers (`method_of_moments_variance_barrier`,
       `method_of_moments_sharp_four_thirds_barrier`, `ratQ_variance_ratio_ge_one_iff`,
       `jensen_even_power_ge_one`, `method_of_moments_ratQ_linear_barrier`,
       `method_of_moments_ratQ_four_thirds_barrier`).
    2. Exact Multinomial-Cayley Set-Partition Repair
       (`exact_singleton_floor_sharp`, `fact_le_fact_mul_pow`, `binom_fact_identity`,
        `fact_double_ge_pow_mul_fact`, `binom_le_two_pow`, `cayley_factorial_absorption`,
        `cayley_term_absorption`, `multinomial_cayley_composition_bound`,
        `stirling_repair_exact_exponent`, `stirling_repair_uniform_factor_bound`).
    3. Unified Even/Odd Pure-Q Biased Krawtchouk Dual-LP Theorem (universal over all
       rational biases q = a/(a+b), block lengths m, degrees k):
       - Exact Krawtchouk elementary symmetric polynomials `eKraw` & orthogonality under
         unnormalized q-biased measure `muSum` (`eKraw_muSum_orthogonality`);
       - Universal evaluation at all-zeros (`krawPoly_all_false`), even-2k & odd-(2k+1)
         dual-LP expectation identities (`even_krawtchouk_dual_lp_expectation`,
         `odd_krawtchouk_dual_lp_expectation`), and certificate nonnegativity
         (`even_krawtchouk_nonneg`, `odd_krawtchouk_nonneg`);
       - Universal Biased Pascal Gap (`biased_krawtchouk_pascal_gap`), Biased Odd-vs-Even
         Sandwich (`biased_krawtchouk_pascal_sandwich`), and uniform specialization
         (`odd_krawtchouk_pascal_gap`).
    4. Coding Lower Bounds, Hamming-Volume Bound, and Exact Even/Odd Tightness:
       - `bch_barrier_monotone_base`, `sumBinom_hamming_volume_bound`
         (`k^k * r^(r - k) * sumBinom r k <= (r + k)^r` for `k <= r`),
       - `hadamard_krawtchouk_tightness`, `rm1_odd_krawtchouk_tightness`,
         `rm1_pascal_gap_exact`, `extended_golay_odd_krawtchouk_tightness` (0 axioms).

  Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
  License: MIT
  Verification: `lean -DwarningAsError=true DerandSunflowerSharp.lean`
                (0 sorry, 0 Classical.choice, 0 custom axioms).
-/

namespace Airr_8DCR4W

namespace DerandSunflowerSharp

/-! ### Part 1: Exact Rational Arithmetic & Method-of-Moments Impossibility Barriers -/

/-- Minimal exact rational number `num / den` with positive natural denominator `den > 0`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : den > 0

namespace RatQ

def one : RatQ := ⟨1, 1, by omega⟩

def le (x y : RatQ) : Prop :=
  x.num * (y.den : Int) ≤ y.num * (x.den : Int)

def mul (x y : RatQ) : RatQ :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def pow (x : RatQ) : Nat → RatQ
  | 0 => one
  | k + 1 => mul (pow x k) x

end RatQ

/-- Exact rational representation of `Var(Y)/mu^2 = (1 + (1 - q)/(q * r))^w - 1`
    for `q = qn / qd` (`qn >= 1, qn <= qd, r >= 1`):
    numerator is `(qn * r + (qd - qn))^w - (qn * r)^w`, denominator is `(qn * r)^w`. -/
def varRatio (qn qd r w : Nat) (hpos : qn * r > 0) : RatQ :=
  ⟨(((qn * r + (qd - qn)) ^ w : Nat) : Int) - (((qn * r) ^ w : Nat) : Int),
   (qn * r) ^ w,
   Nat.pow_pos hpos⟩

/-! ### Part 2: Exact Multinomial-Cayley Set-Partition Repair -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def listSum : List Nat → Nat
  | [] => 0
  | a :: xs => a + listSum xs

def prodCayley : List Nat → Nat
  | [] => 1
  | a :: xs => a ^ (a - 1) * prodCayley xs

def prodFact : List Nat → Nat
  | [] => 1
  | a :: xs => fact a * prodFact xs

/-! ### Part 3: Unified Even/Odd Pure-Q Biased Krawtchouk Dual-LP Theorem -/

/-- Exact cleared-denominator biased Krawtchouk normalization:
    `biasedSum a b m k = sum_{j=0}^k binom m j * a^j * b^(k - j) = b^k * M_k(m, a/(a+b))`. -/
def biasedSum (a b m : Nat) : Nat → Nat
  | 0 => binom m 0
  | k + 1 => b * biasedSum a b m k + binom m (k + 1) * a ^ (k + 1)

/-- Cleared-denominator biased Krawtchouk elementary symmetric polynomial `E_j(x)` on `x : List Bool`:
    `E_j(x) = sum_{|S| = j} prod_{i in S} tildeChi(x_i)`, where `tildeChi(false) = a`, `tildeChi(true) = -b`. -/
def eKraw (a b : Int) : Nat → List Bool → Int
  | 0, _ => 1
  | _ + 1, [] => 0
  | j + 1, bit :: xs => eKraw a b (j + 1) xs + (if bit then -b else a) * eKraw a b j xs

/-- Unnormalized `q`-biased Boolean-cube expectation sum over `{0, 1}^m`
    (with weight `b` on `false` and `a` on `true`, total mass `(a + b)^m`). -/
def muSum (a b : Int) : Nat → (List Bool → Int) → Int
  | 0, f => f []
  | m + 1, f =>
      b * muSum a b m (fun xs => f (false :: xs)) +
      a * muSum a b m (fun xs => f (true :: xs))

/-- Cleared-denominator degree-`k` biased Krawtchouk sum polynomial:
    `krawPoly a b k xs = sum_{j=0}^k b^(k - j) * eKraw a b j xs = b^k * P_k(xs)`. -/
def krawPoly (a b : Int) : Nat → List Bool → Int
  | 0, xs => eKraw a b 0 xs
  | k + 1, xs => b * krawPoly a b k xs + eKraw a b (k + 1) xs

/-- Cleared-denominator odd-`(2k+1)` certificate `Q_{2k+1}(bit :: xs) = (1 - bit) * (krawPoly a b k xs)^2`. -/
def oddKrawCert (a b : Int) (k : Nat) : List Bool → Int
  | [] => 0
  | bit :: xs => (if bit then 0 else 1) * (krawPoly a b k xs * krawPoly a b k xs)

/-! ### Part 4: Coding Lower Bounds, Hamming-Volume Bound & Exact Tightness -/

def sumBinom (n : Nat) : Nat → Nat
  | 0 => binom n 0
  | k + 1 => sumBinom n k + binom n (k + 1)

/-- Prefix binomial sum `sum_{j=0}^k binom n j * x^j * y^(n - j)`. -/
def binomPowSum (n x y : Nat) : Nat → Nat
  | 0 => binom n 0 * y ^ n
  | j + 1 => binomPowSum n x y j + binom n (j + 1) * x ^ (j + 1) * y ^ (n - (j + 1))

end DerandSunflowerSharp

end Airr_8DCR4W


