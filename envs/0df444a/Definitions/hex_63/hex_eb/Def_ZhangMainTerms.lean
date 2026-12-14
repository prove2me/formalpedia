-- Prove2me | Definitions.hex_63.hex_eb.Def_ZhangMainTerms
-- name    : ZhangMainTerms
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T06:41:31.714754+00:00
-- url     : https://prove2.me/theorems/63eb5bed-00be-50b1-800b-247b30a25485
-- title:
--   Zhang sieve main terms (ν_p, φ_1, weight W, main term)
-- statement:
--   Definitions for the main terms of Zhang's GPY sieve (paper Sections 3-5): the Selberg/GPY weight $\lambda(n)$ (abstracted as `zhangW`), $\nu_p(H) = $ number of residue classes occupied by the tuple mod $p$, the multiplicative $\varphi_1$, and the sieve main term. This is a definition-only interface with no theorem.
-- source:
--   Yitang Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014), 1121-1174. https://doi.org/10.4007/annals.2014.179.3.7, Sections 3-5

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve

namespace BoundedPrimeGap

/-!
  Objects attached to Yitang Zhang, "Bounded gaps between primes",
  Annals of Mathematics 179 (2014), Sections 3-5.  This file only fixes the
  notation of the sieve main terms; it contains no theorem, no lemma, no axiom.

  It is the language in which the Open leaf `zhang_sieve_main_terms` is proved.
-/

/-- The Selberg/GPY weight attached to the admissible tuple `h`, in the
    platform's gpy language (cf. the second-moment theorem).  This is the
    λ(n) occurring in Zhang (Annals 179, 2014), (2.4)/(2.11). -/
abbrev zhangW {k : ℕ} (h : Fin k → ℕ) (R : ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 R)).filter
      (fun d => ∏ i, d i ≤ R),
    if (∀ i, d i ∣ n + h i) then lam d else 0

/-- Paper §2, (for a prime p): ν_p(H) = number of distinct residue classes
    occupied by the h_i modulo p.  Admissibility of H is the statement
    ν_p < p for every prime p. -/
def zhangNu {k : ℕ} (h : Fin k → ℕ) (p : ℕ) : ℕ :=
  (Finset.univ.image (fun i : Fin k => h i % p)).card

/-- Paper §3, Lemma 1: ϕ_1 multiplicative with ϕ_1(p) = ν_p, supported on
    squarefree integers.  Here as a product over the prime divisors of d. -/
noncomputable def zhangVarphi1 {k : ℕ} (h : Fin k → ℕ) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, zhangNu h p

/-- Paper §3, Lemma 1: ϕ_2 multiplicative with ϕ_2(p) = ν_p − 1. -/
noncomputable def zhangVarphi2 {k : ℕ} (h : Fin k → ℕ) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, (zhangNu h p - 1)

/-- Paper §4 (4.2): T_1 = Σ_{d_1,d_2 | P} μ(d_1)μ(d_2) ϕ_1([d_1,d_2])/[d_1,d_2] g(d_1)g(d_2),
    the arithmetic sum whose product with x is the main term of S_1 (see (4.1)). -/
noncomputable def zhangT1 (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ d1 ∈ (zhangP x).divisors, ∑ d2 ∈ (zhangP x).divisors,
    (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
    (zhangVarphi1 h (Nat.lcm d1 d2) : ℝ) / (Nat.lcm d1 d2 : ℝ) *
    zhangG x d1 * zhangG x d2

/-- Paper §5, after (5.2): T_2 = Σ_{d_1,d_2 | P} μ(d_1)μ(d_2) ϕ_2([d_1,d_2])/φ([d_1,d_2]) g(d_1)g(d_2),
    whose product with k_0 x is the main term of S_2 (see (5.4)). -/
noncomputable def zhangT2 (x : ℕ) {k : ℕ} (h : Fin k → ℕ) : ℝ :=
  ∑ d1 ∈ (zhangP x).divisors, ∑ d2 ∈ (zhangP x).divisors,
    (ArithmeticFunction.moebius d1 : ℝ) * (ArithmeticFunction.moebius d2 : ℝ) *
    (zhangVarphi2 h (Nat.lcm d1 d2) : ℝ) / (Nat.totient (Nat.lcm d1 d2) : ℝ) *
    zhangG x d1 * zhangG x d2

/-- Paper (3.1)/(4.20) coefficient: C(2l_0, l_0)/(k_0 + 2l_0)!. -/
noncomputable def zhangCoeff1 : ℝ :=
  (Nat.choose (2 * zhangL0) zhangL0 : ℝ) /
    (Nat.factorial (zhangK + 2 * zhangL0) : ℝ)

/-- Paper (3.2)/(5.6) coefficient: C(2l_0 + 2, l_0 + 1)/(k_0 + 2l_0 + 1)!. -/
noncomputable def zhangCoeff2 : ℝ :=
  (Nat.choose (2 * zhangL0 + 2) (zhangL0 + 1) : ℝ) /
    (Nat.factorial (zhangK + 2 * zhangL0 + 1) : ℝ)

/-- Paper (3.1): T_1* = coeff_1 · S · (log D)^{k_0+2l_0}. -/
noncomputable def zhangT1star (S : ℝ) (x : ℕ) : ℝ :=
  zhangCoeff1 * S * (Real.log (zhangD x)) ^ (zhangK + 2 * zhangL0)

/-- Paper (3.2): T_2* = coeff_2 · S · (log D)^{k_0+2l_0+1}. -/
noncomputable def zhangT2star (S : ℝ) (x : ℕ) : ℝ :=
  zhangCoeff2 * S * (Real.log (zhangD x)) ^ (zhangK + 2 * zhangL0 + 1)

/-- The common normalised positive main term C · x · (log x)^{k_0+2l_0+1}
    of (5.7), after absorbing the singular series S and all combinatorial
    constants (binomial coefficients, factorials, the factor (1+4ϖ)/4
    converting log D to L = log x). -/
noncomputable def zhangMainTerm (x : ℕ) (C : ℝ) : ℝ :=
  C * (x : ℝ) * (Real.log (x : ℝ)) ^ (zhangK + 2 * zhangL0 + 1)

/-- Paper §5: κ_2 ≤ κ_1 · k_0(k_0+2l_0+1)(1+4ϖ)/((2l_0+1)(2l_0+2)).
    With ϖ = 1/1168, l_0 = 180 this ratio is
    k_0(k_0+2l_0+1)(293/292)/((2l_0+1)(2l_0+2)). -/
noncomputable def zhangKappa2Bound (κ1 : ℝ) : ℝ :=
  κ1 * ((zhangK : ℝ) * (zhangK + 2 * zhangL0 + 1) * (293 / 292 : ℝ) /
    ((2 * zhangL0 + 1) * (2 * zhangL0 + 2)))

end BoundedPrimeGap


