-- Prove2me | Definitions.hex_34.hex_fe.Def_LL_SPLIT_jutila_meansq1129_jutA1129
-- name    : LL_SPLIT_jutila_meansq1129_jutA1129
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T21:28:30.917827+00:00
-- url     : https://prove2.me/theorems/34fe9f0c-359e-5421-a8e7-53c84a7f0478
-- title:
--   Divisor sum $a(n)=\sum_{d\mid n}\lambda_d$ of the Barban and Vehov weights
-- statement:
--   For real $z_1,z_2$ and $n\in\mathbb N$, $a(n)=\sum_{d\mid n}\lambda_d$, the sum over the positive divisors of $n$, with $\lambda_d$ the Barban and Vehov weights; for $n=0$ the divisor set is empty and $a(0)=0$.

import Mathlib
import Definitions.hex_fc.hex_95.Def_LL_SPLIT_jutila_meansq1129_jutLam1129

namespace LL_SPLIT_jutila_meansq1129

noncomputable section

open Finset Real

def jutA1129 (z₁ z₂ : ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, jutLam1129 z₁ z₂ d

end

end LL_SPLIT_jutila_meansq1129


