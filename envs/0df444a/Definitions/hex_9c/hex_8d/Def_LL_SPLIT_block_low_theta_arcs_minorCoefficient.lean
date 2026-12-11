-- Prove2me | Definitions.hex_9c.hex_8d.Def_LL_SPLIT_block_low_theta_arcs_minorCoefficient
-- name    : LL_SPLIT_block_low_theta_arcs_minorCoefficient
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-11T15:06:43.984858+00:00
-- url     : https://prove2.me/theorems/9c8d3408-1b97-575a-9941-cb0ccc8e4186
-- title:
--   Minor arc Fourier coefficient
-- statement:
--   For natural $n$, the integral over $\alpha\in(0,1]$ outside the major arcs of $e(-n\alpha)R(\alpha)$, Lebesgue measure.

import Mathlib
import Definitions.hex_6c.hex_08.Def_LL_SPLIT_block_low_theta_arcs_representationPolynomial
import Definitions.hex_b8.hex_31.Def_LL_SPLIT_block_low_theta_arcs_majorArcs

namespace LL_SPLIT_block_low_theta_arcs

noncomputable section

open Real Complex MeasureTheory
open scoped BigOperators Topology
open scoped Classical

noncomputable def minorCoefficient (X Y H P : ℝ) (n : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P)ᶜ,
    fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      representationPolynomial X Y P (α : AddCircle (1 : ℝ))

end

end LL_SPLIT_block_low_theta_arcs


