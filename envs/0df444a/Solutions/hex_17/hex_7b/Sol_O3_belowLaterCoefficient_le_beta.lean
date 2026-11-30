-- Prove2me | solution 1 for O3.belowLaterCoefficient_le_beta
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:10:48.547111+00:00
-- url     : https://prove2.me/submissions/b6a0249d-6a41-43c0-b374-760dd4c18619

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Theorems.hex_1e.hex_22.Thm_O3_belowLaterCoefficient

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {M lambda sigma : ℝ}
    (hM : 0 < M) (hlambda : 0 < lambda) (hsigma : 0 < sigma)
    {k : ℕ} (hk : 1 ≤ k) :
    M * (belowWeightIncrement M (belowTau M lambda sigma) k) ^ 2 /
        belowWeight M (belowTau M lambda sigma) (k + 1) ≤
      1 + lambda * sigma * belowWeight M (belowTau M lambda sigma) k := by
  rw [belowLaterCoefficient hM hlambda hsigma hk]
  linarith
end O3
