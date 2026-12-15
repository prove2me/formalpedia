-- Prove2me | Definitions.hex_8f.hex_32.Def_AdaptiveRefresh_Main_Reduction_ContractionEnergy
-- name    : AdaptiveRefresh_Main_Reduction_ContractionEnergy
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:41:44.562403+00:00
-- url     : https://prove2.me/theorems/8f3214ba-bdcf-529e-a9e3-58ab3e2229c7
-- title:
--   Weighted graph energy for expander contraction
-- statement:
--   The graph energy is the quadratic form of the Laplacian at a vertex potential.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_33.hex_9f.Def_AdaptiveRefresh_Main_ReductionSpecification

set_option autoImplicit false
open SpectralSparsify.Sampling

namespace AdaptiveRefresh.Main.Reduction

noncomputable def weightedEnergy (n : ℕ) (G : Graph) (x : Fin n → ℝ) : ℝ :=
  lapForm (pairWeights n G) x

end AdaptiveRefresh.Main.Reduction


