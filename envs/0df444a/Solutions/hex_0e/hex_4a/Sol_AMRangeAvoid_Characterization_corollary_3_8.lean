-- Prove2me | solution 1 for AMRangeAvoid.Characterization.corollary_3_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:15:24.830461+00:00
-- url     : https://prove2.me/submissions/e816450b-a6f1-440f-905b-8e43b26be7ea

import Theorems.hex_fb.hex_16.Thm_AMRangeAvoid_Characterization_theorem_3_3
import Theorems.hex_61.hex_a8.Thm_AMRangeAvoid_Characterization_theorem_3_5
import Theorems.hex_99.hex_d7.Thm_AMRangeAvoid_Characterization_theorem_3_7
import Theorems.hex_f2.hex_85.Thm_AMRangeAvoid_Characterization_Aux_rhs_of_reduces_sslb

open AMRangeAvoid.Characterization

theorem solution (problem : PromiseProblem) (hAM : InPrAM problem) :
    PromiseReduces problem SSLB ↔
      ∃ V : AMVerifier, WitnessesAM problem V ∧
        SearchReducesToAvoid (TargetedHitting problem V) := by
  constructor
  · intro hred
    exact Aux.rhs_of_reduces_sslb problem hred theorem_3_3 theorem_3_5
  · rintro ⟨V, hV, hS⟩
    exact theorem_3_7 problem V hV hS
