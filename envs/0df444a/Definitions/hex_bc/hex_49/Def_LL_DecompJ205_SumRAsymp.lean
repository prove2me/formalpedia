-- Prove2me | Definitions.hex_bc.hex_49.Def_LL_DecompJ205_SumRAsymp
-- name    : LL_DecompJ205_SumRAsymp
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:41:15.113388+00:00
-- url     : https://prove2.me/theorems/bc496e1a-134f-5dc4-85bd-0201e75035ca
-- title:
--   The window asymptotic for $\sum R(n)$
-- statement:
--   For $K:\mathbb N\to\mathbb N$, the proposition: if eventually $1\le K(N)\le N/(\log N)^3$, and $J(N,K(N))/(K(N)^2N)\to0$, then $\sum_{n=N-K(N)}^{N+K(N)}R(n)\big/\bigl(2K(N)N\bigr)\to1$ as $N\to\infty$, with truncated natural subtraction in $N-K(N)$.

import Mathlib
import Definitions.hex_70.hex_19.Def_LL_DecompJ205_Jg
import Definitions.hex_7f.hex_0e.Def_LL_DecompJ205_Rg

namespace LL_DecompJ205

noncomputable section

open Real Chebyshev Finset Filter Topology

def SumRAsymp (K : ℕ → ℕ) : Prop :=
  (∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3) →
    Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc (N - K N) (N + K N), Rg n) / (2 * (K N : ℝ) * N)) atTop (nhds 1)

end

end LL_DecompJ205


