-- Prove2me | Definitions.hex_cb.hex_d2.Def_LL_SPLIT_block_low_theta_arcs_A2
-- name    : LL_SPLIT_block_low_theta_arcs_A2
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:03:49.414239+00:00
-- url     : https://prove2.me/theorems/cbd20385-f134-5d98-bf26-825cfcd0e60a
-- title:
--   Singular series term $A(n,q)$
-- statement:
--   For natural $n,q$, $A(n,q)=\mu(q)\varphi(q)^{-2}\sum e(-an/q)S(q,a)$, the sum over $0\le a<q$ with $\gcd(a,q)=1$, where the argument of $e$ is the real number $-(an)/q$.

import Mathlib
import Definitions.hex_e2.hex_65.Def_LL_SPLIT_block_low_theta_arcs_ee
import Definitions.hex_91.hex_37.Def_LL_SPLIT_block_low_theta_arcs_gaussS

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex

noncomputable def A2 (n q : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℂ) / ((Nat.totient q : ℂ) ^ 2) *
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      gaussS q a * ee (-((a * n : ℕ) : ℝ) / q)

end

end LL_SPLIT_block_low_theta_arcs


