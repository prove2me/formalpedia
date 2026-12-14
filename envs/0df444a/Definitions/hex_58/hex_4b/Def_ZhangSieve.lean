-- Prove2me | Definitions.hex_58.hex_4b.Def_ZhangSieve
-- name    : ZhangSieve
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T06:41:08.305799+00:00
-- url     : https://prove2.me/theorems/584bfa9a-6cfc-5c12-9a44-58aff850f562
-- title:
--   Zhang sieve parameters (k_0, l_0, D, P, G, λ, θ, S_1, S_2)
-- statement:
--   Definitions fixed by Yitang Zhang, *Bounded gaps between primes* (Ann. of Math. 179, 2014), Sections 1-2 and 6: the constants $k_0 = 3\,500\,000$, $\ell_0 = 180$, the Sieve level $D(x)$, the primes $P(x)$ in the support, the GPY factor $G(x,y)$, the weight $\lambda$, the theta function, and the sums $S_1,S_2$. This file has no mathematical claim; it fixes the language for the second-moment milestone.
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, Sections 1-2 and 6

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2

namespace BoundedPrimeGap

/-!
  Objects attached to Yitang Zhang, "Bounded gaps between primes",
  Annals of Mathematics 179 (2014), 1121-1174.  Every definition below is a
  direct transcription of the notation fixed in the paper, Sections 1-2 and 6.

  The goal theorem `zhang_dhl_3500000_2` is the paper's Theorem 1; this file
  only fixes the language in which its proof is stated.  It contains no
  mathematical claim: no theorem, no lemma, no axiom.
-/

/-- Paper §2: k_0 = 3.5 * 10^6. -/
def zhangK : ℕ := 3500000

/-- Paper §2: l_0 = 180. -/
def zhangL0 : ℕ := 180

/-- Paper §2: varpi = 1/1168, the exponent in D = x^{1/4+varpi}. -/
noncomputable def zhangVarpi : ℝ := (1 : ℝ) / 1168

/-- Paper (2.5): D = x^{1/4+varpi}. -/
noncomputable def zhangD (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 4 + zhangVarpi)

/-- Paper (2.9): P = product of the primes p < D_1 = x^{varpi}. -/
noncomputable def zhangP (x : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range x).filter
      (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x : ℝ) ^ zhangVarpi), p

/-- Paper §2, after (2.10): g(y) = (1/(k_0+l_0)!) (log(D/y))^{k_0+l_0}
    for y < D and g(y) = 0 for y >= D.  The multiplicative prefactor of (2.4)
    is absorbed in the normalisation of the sieve, as in (2.11). -/
noncomputable def zhangG (x : ℕ) (y : ℕ) : ℝ :=
  if (y : ℝ) < zhangD x then
    (Real.log (zhangD x / (y : ℝ))) ^ (zhangK + zhangL0) /
      (Nat.factorial (zhangK + zhangL0) : ℝ)
  else 0

/-- Paper (2.11): lambda(n) = sum over d | (P(n),P) of mu(d) g(d),
    where P(n) = prod_i (n + h_i). -/
noncomputable def zhangLambda (x : ℕ) {k : ℕ} (h : Fin k → ℕ) (n : ℕ) : ℝ :=
  ∑ d ∈ Nat.divisors (Nat.gcd (∏ i : Fin k, (n + h i)) (zhangP x)),
    (ArithmeticFunction.moebius d : ℝ) * zhangG x d

/-- Paper §2: theta(n) = log n if n is prime, 0 otherwise. -/
noncomputable def zhangTheta (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

/-- Paper (2.1): S_1 = sum_{n ~ x} lambda(n)^2, with n ~ x meaning x <= n < 2x. -/
noncomputable def zhangS1 (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico x (2 * x), (zhangLambda x h n) ^ 2

/-- Paper (2.2): S_2 = sum_{n ~ x} (sum_i theta(n+h_i)) lambda(n)^2. -/
noncomputable def zhangS2 (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ n ∈ Finset.Ico x (2 * x),
    (∑ i : Fin k, zhangTheta (n + h i)) * (zhangLambda x h n) ^ 2

/-- Paper (2.3), left hand side: S_2 - log(3x) S_1.  Positivity of this
    expression for large x forces two primes in some translate. -/
noncomputable def zhangGain (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  zhangS2 x h - Real.log (3 * x : ℝ) * zhangS1 x h

/-- Paper §2, after (2.2): C_i(d) = { c : 1 <= c <= d, (c,d)=1,
    P(c-h_i) == 0 (mod d) }.  The last condition is written as the integer
    divisibility d | prod_j (c + h_j - h_i), which is P(c-h_i).  Taking
    c in range d already encodes 1 <= c <= d up to the representative c=d,
    which is coprime to d only when d=1 (a harmless boundary case). -/
def zhangCi (d : ℕ) {k : ℕ} (h : Fin k → ℕ) (i : Fin k) : Finset ℕ :=
  (Finset.range d).filter (fun c =>
    c.Coprime d ∧ ((d : ℤ) ∣ ∏ j : Fin k, ((c : ℤ) + (h j : ℤ) - (h i : ℤ))))

/-- Paper §2: Delta(gamma; d,c) = sum_{n~x, n=c(d)} gamma(n)
    - (1/phi(d)) sum_{n~x, (n,d)=1} gamma(n). -/
noncomputable def zhangDisc (x d c : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then zhangTheta n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then zhangTheta n else 0)

/-- Paper (2.7), with the Lambda-to-theta replacement of §6.  This is the
    error which Theorem 2 of the paper bounds. -/
noncomputable def zhangError (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter (fun d : ℕ => (d : ℝ) < (zhangD x) ^ 2),
      ∑ c ∈ zhangCi d h i, |zhangDisc x d c|

end BoundedPrimeGap


