-- Prove2me | Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour
-- name    : ZhangLemma2Contour
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T10:41:02.133248+00:00
-- url     : https://prove2.me/theorems/32d23f82-731c-593a-9d0d-d97cebf0e8b2
-- title:
--   Zhang Lemma 2 contour and Dirichlet-series interface
-- statement:
--   Interface objects for Zhang (2014), §3 Lemma 2: the local factor $\vartheta_1(d,s)$, the truncated Euler product $G_1(y,s)$, the Dirichlet-series coefficients $A_1(d,r)=\mu(r)\varphi_1(r)1_{(r,d)=1}$, and the high-order Mellin integrand and contour integral.
--
--   These definitions are used by the (L2-DS), (L2-INT), and (L2-SHIFT) nodes. They contain no mathematical claims.
--
--   Matches Zhang (2014), §3 Lemma 2, equations before (3.3).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms

/-!
  Interface definitions for Zhang (Annals 179, 2014), §3 Lemma 2, in the
  language of the GPY sieve.  This file contains only definitions and opens;
  all mathematical claims are separate theorem nodes.
-/

namespace BoundedPrimeGap

open Complex MeasureTheory intervalIntegral Filter
open scoped Interval BigOperators Topology

set_option autoImplicit false

/-- Paper §3, before Lemma 2: the local factor
    `ϑ₁(d,s) = ∏_{p|d} (1 - ν_p / p^{1+s})^{-1}`. -/
noncomputable def zhangTheta1Local {k : ℕ} (h : Fin k → ℕ) (d : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ d.primeFactors, (1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s))⁻¹

/-- Paper §3, Lemma 2: the Euler product `G₁(s)`, truncated to primes `< y`. -/
noncomputable def zhangG1Truncated {k : ℕ} (h : Fin k → ℕ) (y : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    (1 - (zhangNu h p : ℂ) / (p : ℂ) ^ (1 + s)) *
      ((1 - (1 : ℂ) / (p : ℂ) ^ (1 + s)) ^ (zhangK : ℕ))⁻¹

/-- Paper §3, Lemma 2: `A₁(d,s) = Σ_{(r,d)=1} μ(r)φ₁(r)/r^{1+s}`. -/
noncomputable def zhangA1Series {k : ℕ} (h : Fin k → ℕ) (d : ℕ) : ℕ → ℂ :=
  fun r => if r.Coprime d then
    (ArithmeticFunction.moebius r : ℂ) * (zhangVarphi1 h r : ℂ)
  else 0

/-- Paper §3, Lemma 2: the full Dirichlet-series Mellin integrand
    `A₁(d,s) (D/d)^s / s^{k₀+l₀+1}`. -/
noncomputable def zhangLemma2IntegrandFull {k : ℕ} (h : Fin k → ℕ)
    (x d : ℕ) (s : ℂ) : ℂ :=
  LSeries (zhangA1Series h d) (1 + s) *
    (zhangD x / (d : ℝ) : ℂ) ^ s /
      s ^ (zhangK + zhangL0 + 1)

/-- The height-truncated contour integral of `zhangLemma2IntegrandFull`,
    with the `1/(2π)` factor obtained from `ds = i dt`. -/
noncomputable def zhangLemma2ContourIntegralFull {k : ℕ} (h : Fin k → ℕ)
    (x d : ℕ) (c T : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in -T..T,
      zhangLemma2IntegrandFull h x d ((c : ℂ) + (t : ℂ) * Complex.I)

end BoundedPrimeGap


