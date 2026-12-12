-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.cert_birkhoff_infimum_e2b3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:37:24.102875+00:00
-- url     : https://prove2.me/submissions/b7d4bc47-b266-41c6-ba83-b206f2a1b895

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution :
    qLt ⟨1, 41, by decide⟩ ⟨1, 14, by decide⟩ ∧
    qLt ⟨1, 14, by decide⟩ ⟨1, 5, by decide⟩ ∧
    qLt ⟨1, 5, by decide⟩ ⟨1, 2, by decide⟩ := by
  decide
