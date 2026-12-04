-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.six_procedures_degree_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T16:23:40.818154+00:00
-- url     : https://prove2.me/submissions/90e73626-d19a-42f0-a150-383876fcf139
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a1.hex_ed.Def_OAI_SelectedKernelProfiles
import Theorems.hex_e2.hex_10.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtProcedure_forward_degree_one
import Theorems.hex_9c.hex_3e.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_crtProcedure_inverse_degree_one
import Theorems.hex_eb.hex_c3.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationProcedure_forward_degree_one
import Theorems.hex_c1.hex_b2.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_permutationProcedure_inverse_degree_one
import Theorems.hex_bd.hex_d7.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshProcedure_forward_degree_one
import Theorems.hex_6c.hex_64.Thm_OAI_Computability_NearSquareRoot_FixedCandidate_CandidateParameters_walshProcedure_inverse_degree_one

open OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters

theorem solution : ∀ kind : TransportKind, Nonempty (Procedure 1 kind) := by
  intro k
  cases k with
  | crt b =>
      cases b
      · exact crtProcedure_forward_degree_one
      · exact crtProcedure_inverse_degree_one
  | permutation b =>
      cases b
      · exact permutationProcedure_forward_degree_one
      · exact permutationProcedure_inverse_degree_one
  | walsh b =>
      cases b
      · exact walshProcedure_forward_degree_one
      · exact walshProcedure_inverse_degree_one
