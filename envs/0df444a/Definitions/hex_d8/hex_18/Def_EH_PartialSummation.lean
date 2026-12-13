-- Prove2me | Definitions.hex_d8.hex_18.Def_EH_PartialSummation
-- name    : EH_PartialSummation
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:09:50.509849+00:00
-- url     : https://prove2.me/theorems/d818a1d8-e804-55c4-8bc4-0c18130feab7
-- title:
--   The weight whose partial sums give the prime-counting error
-- statement:
--   For $q \ge 1$, a residue $a \bmod q$ and $m \in \mathbb{N}$ defines
--   $$f_{q,a}(m) = \mathbf 1[m \text{ prime},\ m \equiv a \ (q)] - \frac{\mathbf 1[m \text{ prime}]}{\varphi(q)}$$
--   (`fErr`), so that $\sum_{m \le N} f_{q,a}(m) = \pi(N; q, a) - \pi(N)/\varphi(q)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PartialSummation.lean

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The indicator combination whose partial sums are `π(N; q, a) − π(N)/φ(q)`. -/
noncomputable def fErr (q : ℕ) (a : ZMod q) (m : ℕ) : ℝ :=
  (if ((m : ℕ) : ZMod q) = a ∧ m.Prime then 1 else 0) -
    (if m.Prime then 1 else 0) / (q.totient : ℝ)

end ElliottHalberstam


