-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.cert_birkhoff_infimum_e2b3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:35:51.561203+00:00
-- url     : https://prove2.me/submissions/af792954-f54d-42aa-a6f0-453dc272ae77

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3
theorem solution :
    qLt ⟨1, 41, by decide⟩ ⟨1, 14, by decide⟩ ∧
    qLt ⟨1, 14, by decide⟩ ⟨1, 5, by decide⟩ ∧
    qLt ⟨1, 5, by decide⟩ ⟨1, 2, by decide⟩ := by
  unfold qLt; decide
