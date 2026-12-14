-- Prove2me | Definitions.hex_0e.hex_80.Def_ZhangTypeI_II_Interface
-- name    : ZhangTypeI_II_Interface
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T15:34:51.314885+00:00
-- url     : https://prove2.me/theorems/0e80f808-d2aa-57ff-94a3-990197b7afe5
-- title:
--   Zhang Type I/II interface (Kloosterman phase)
-- statement:
--   Peeled complete exponential sum phase
--   e(c_1 n^{-1}/d_1 + c_2 (n+l)^{-1}/d_2) used in Zhang (2014) Lemma 11 (§3, (3.9)),
--   written over raw naturals without ZMod typeclass dependencies. Contains no mathematical claim.
--
--   Matches Zhang (2014), §3 Lemma 11.
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib

namespace BoundedPrimeGap

/-! Peeled phase for Zhang §3 Lemma 11.  This is the complete exponential
    sum e(c1*n^{-1}/d1 + c2*(n+l)^{-1}/d2) written without a `ZMod` typeclass
    dependency, so the L11 interface can be stated over raw naturals. -/
noncomputable def klPhase (d1 d2 c1 c2 l n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((c1 * (n % d1) : ℕ) : ℂ) / (d1 : ℂ) + ((c2 * ((n + l) % d2) : ℕ) : ℂ) / (d2 : ℂ)))

end BoundedPrimeGap


