-- Prove2me | Definitions.hex_df.hex_c3.Def_AdaptiveRefresh_Main_Reduction_WeightedPoincare
-- name    : AdaptiveRefresh_Main_Reduction_WeightedPoincare
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T01:25:15.25527+00:00
-- url     : https://prove2.me/theorems/dfc35eab-7d5d-50f5-8527-7c92ed04b255
-- title:
--   Weighted cut variation and quadratic energy
-- statement:
--   Define the finite weighted degree, mass, cut variation, and quadratic energy.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace AdaptiveRefresh.Main.Reduction

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def positiveSupport (f : V → ℝ) : Finset V :=
  open Classical in Finset.univ.filter fun v => 0 < f v

noncomputable def cutIndicator (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then 1 else 0

noncomputable def weightedVariation (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * |f u - f v|

noncomputable def vertexMass (d f : V → ℝ) : ℝ :=
  ∑ u, d u * f u

noncomputable def weightedSquaredDifferences (w : V → V → ℝ) (f : V → ℝ) : ℝ :=
  ∑ u, ∑ v, w u v * (f u - f v) ^ 2

noncomputable def weightedDegree (w : V → V → ℝ) (u : V) : ℝ :=
  ∑ v, w u v

end AdaptiveRefresh.Main.Reduction


