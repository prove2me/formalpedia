-- Prove2me | solution 1 for ProperDelayMajorization.Herm2.coupledMode_isPSD
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:20:11.178094+00:00
-- url     : https://prove2.me/submissions/20de521a-83fa-4b7e-aa74-745e51597948

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM
import Theorems.hex_4e.hex_ae.Thm_ProperDelayMajorization_Herm2_coupledMode_det

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (d : Int) (hd : 0 ≤ d) : (coupledMode d).isPSD := by
  refine ⟨hd, hd, ?_⟩
  rw [coupledMode_det]
  exact Int.le_refl 0
