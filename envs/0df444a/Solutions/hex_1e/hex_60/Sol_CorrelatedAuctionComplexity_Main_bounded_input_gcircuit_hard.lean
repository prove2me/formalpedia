-- Prove2me | solution 1 for CorrelatedAuctionComplexity.Main.bounded_input_gcircuit_hard
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:54.653563+00:00
-- url     : https://prove2.me/submissions/0588e1d2-ca18-4be2-84a7-14620da72296

import Theorems.hex_7e.hex_15.Thm_CorrelatedAuctionComplexity_Main_eol_to_quasi_eol
import Theorems.hex_ca.hex_3c.Thm_CorrelatedAuctionComplexity_Main_threshold_to_gcircuit
import Theorems.hex_70.hex_87.Thm_ContiguousCake597_Approximate_eol_reduces_threshold
import Theorems.hex_72.hex_1f.Thm_ConstrSOSP_searchReduces_trans
import Definitions.hex_ea.hex_86.Def_CorrelatedAuctionComplexity_Main_SearchProblems

set_option autoImplicit false

open CorrelatedAuctionComplexity.Main

theorem solution :
    ∃ ε : ℚ, 0 < ε ∧ PPADHard (gcircuitSearch ε) := by
  refine ⟨1/1000, by norm_num, fun Q hQ => ?_⟩
  have h1 := ConstrSOSP.searchReduces_trans _ _ _ hQ.2 eol_to_quasi_eol
  have h2 := ConstrSOSP.searchReduces_trans _ _ _ h1
    ContiguousCake597.Approximate.eol_reduces_threshold
  exact ConstrSOSP.searchReduces_trans _ _ _ h2 threshold_to_gcircuit
