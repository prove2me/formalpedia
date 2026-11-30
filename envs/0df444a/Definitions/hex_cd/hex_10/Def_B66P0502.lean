-- Prove2me | Definitions.hex_cd.hex_10.Def_B66P0502
-- name    : B66P0502
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:41:49.579175+00:00
-- url     : https://prove2.me/theorems/cd109f00-cce1-5835-9cd0-f5d7caef5dd2
-- title:
--   Finite hypergeometric boundary payoff
-- statement:
--   Rational payoff specified by the cut t=floor(pk/n) and a single binomial-coefficient mass; class and sample complements are identified.
-- source:
--   Formalized research result, inventory entry P05-02.

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

namespace OddSampling

/-- The one-boundary formula for the expected absolute normalized deviation of a
uniform sample of size `k` from `p` positive and `n-p` negative positions.
The sign-class amplitudes are `1/p` and `-1/(n-p)`. -/
def boundary (n p k : ℕ) : ℚ :=
  let t := p*k/n
  2*(p-t:ℕ)*(k-t:ℕ)*(p.choose t)*((n-p).choose (k-t)) /
    ((n.choose k : ℚ)*p*(n-p:ℕ))

/-- It suffices to index each sign class and sample by its smaller side. -/
def payoff (n p k : ℕ) : ℚ := boundary n (min p (n-p)) (min k (n-k))

end OddSampling


