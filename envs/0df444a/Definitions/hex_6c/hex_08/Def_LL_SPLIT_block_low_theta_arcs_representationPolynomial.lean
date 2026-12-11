-- Prove2me | Definitions.hex_6c.hex_08.Def_LL_SPLIT_block_low_theta_arcs_representationPolynomial
-- name    : LL_SPLIT_block_low_theta_arcs_representationPolynomial
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:06:07.709673+00:00
-- url     : https://prove2.me/theorems/6c08aefd-9093-504f-b15a-4954a72dbb1d
-- title:
--   Generating function $R(\alpha)$
-- statement:
--   For $\alpha$ on the circle $\mathbb R/\mathbb Z$, $R(\alpha)=\sum e((k+m^2)\alpha)$ over the prime and rough pairs $(k,m)$.

import Mathlib
import Definitions.hex_10.hex_ee.Def_LL_SPLIT_block_low_theta_arcs_roughPairs

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def representationPolynomial (X Y P : ℝ) (α : AddCircle (1 : ℝ)) : ℂ :=
  ∑ v ∈ roughPairs X Y P, fourier (v.1 + v.2 ^ 2 : ℕ) α

end

end LL_SPLIT_block_low_theta_arcs


