-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.walshBuild_inverse_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-04T00:22:28.953109+00:00
-- url     : https://prove2.me/submissions/69de02c2-d0ae-48b2-a7c2-95963211c72e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_f2.hex_e5.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshTape_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : Nonempty (Procedure 1 (.walsh true)) := by
  exact walshTape_inverse_degree_one
