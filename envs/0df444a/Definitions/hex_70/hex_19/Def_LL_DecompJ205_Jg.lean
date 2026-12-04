-- Prove2me | Definitions.hex_70.hex_19.Def_LL_DecompJ205_Jg
-- name    : LL_DecompJ205_Jg
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-04T22:40:46.24647+00:00
-- url     : https://prove2.me/theorems/7019cbb2-ea9b-5c02-b5fe-023d65f9f3c2
-- title:
--   Goldston's mean square $J(N,h)$
-- statement:
--   For reals $N,h$, $J(N,h)=\int_1^N\bigl(\theta(x+h)-\theta(x)-h\bigr)^2\,dx$, an oriented interval integral, where $\theta(x)=\sum_{p\le x}\log p$; a non integrable integrand gives $0$.

import Mathlib

namespace LL_DecompJ205

noncomputable section

open Real Chebyshev Finset Filter Topology

noncomputable def Jg (N h : ℝ) : ℝ := ∫ x in (1 : ℝ)..N, (θ (x + h) - θ x - h) ^ 2

end

end LL_DecompJ205


