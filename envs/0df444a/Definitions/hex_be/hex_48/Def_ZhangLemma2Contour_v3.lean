-- Prove2me | Definitions.hex_be.hex_48.Def_ZhangLemma2Contour_v3
-- name    : ZhangLemma2Contour_v3
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-15T03:34:48.571921+00:00
-- url     : https://prove2.me/theorems/be481485-9c68-58ea-bf9a-091c3cdc3d41
-- title:
--   Corrected Lemma 2 interface v3 (finite A1 sum)
-- statement:
--   Corrected (v3) interface for Zhang (2014) section 3 Lemma 2 after the
--   community counterexamples to the old O3/O4.  Defines the finite arithmetic sum
--   A1(d) = sum_{(r,d)=1} mu(r) phi_1(r)/r * g(dr), so that the Perron inversion is
--   stated for A1(d) alone (independent of sieve weights) and the main term has the
--   logarithmic size (log x)^l0 matching the contour.  Contains no theorem and no
--   mathematical claim.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms
import Definitions.hex_32.hex_d2.Def_ZhangLemma2Contour

/-!
  Corrected (v3) interface for Zhang (Annals 179, 2014), section 3 Lemma 2.
  After the community counterexamples to the old O3/O4, the Perron identity
  is stated for the arithmetic sum A1(d) itself: both sides are independent
  of the sieve weights (lambda, R), and the main term of (3.3) has the
  logarithmic size (log x)^l0, matching the contour.  Definitions only.
-/

namespace BoundedPrimeGap

open Complex Filter

set_option autoImplicit false

/-- Paper section 3 Lemma 2: the finite arithmetic sum
    A1(d) = sum_{(r,d)=1} mu(r) phi_1(r)/r * g(dr), where
    g(y) = (log(D/y))^(k0+l0)/(k0+l0)! for y<D and g(y)=0 for y>=D.
    Since g(dr)=0 once dr >= D, this is a finite sum. -/
noncomputable def zhangA1Sum {k : ℕ} (h : Fin k → ℕ) (x d : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 (Nat.ceil (zhangD x / (d : ℝ))),
    if r.Coprime d then
      (ArithmeticFunction.moebius r : ℂ) * (zhangVarphi1 h r : ℂ) / (r : ℂ) *
        (zhangG x (d * r) : ℂ)
    else 0

end BoundedPrimeGap


