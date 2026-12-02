-- Prove2me | Definitions.hex_fc.hex_95.Def_LL_SPLIT_jutila_meansq1129_jutLam1129
-- name    : LL_SPLIT_jutila_meansq1129_jutLam1129
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-01T21:28:09.173772+00:00
-- url     : https://prove2.me/theorems/fc956f1c-06b6-5465-ab9d-ce03c53d7567
-- title:
--   Barban and Vehov weights $\lambda_d$
-- statement:
--   For real $z_1,z_2$ and $d\in\mathbb N$: $\lambda_d=\mu(d)$ if $d<z_1$; $\lambda_d=\mu(d)\log(z_2/d)/\log(z_2/z_1)$ if $z_1\le d\le z_2$; $\lambda_d=0$ if $d>z_2$. Here $\mu$ is the Mobius function.

import Mathlib

namespace LL_SPLIT_jutila_meansq1129

noncomputable section

open Finset Real

def jutLam1129 (z₁ z₂ : ℝ) (d : ℕ) : ℝ :=
  if (d : ℝ) < z₁ then (ArithmeticFunction.moebius d : ℝ)
  else if (d : ℝ) ≤ z₂ then
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (z₂ / d) / Real.log (z₂ / z₁))
  else 0

end

end LL_SPLIT_jutila_meansq1129


