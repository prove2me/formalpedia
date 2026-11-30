-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.WeightedRace.bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T02:28:55.070811+00:00
-- url     : https://prove2.me/submissions/0a61360f-5a68-46e8-a22d-ea67568a39b8

import Definitions.hex_b6.hex_9a.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryFinalSolver
import Definitions.hex_64.hex_1b.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted
import Theorems.hex_8d.hex_aa.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_optimized_solvedInTime_384055881637_200000000000


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open WeightedCache3SUMRefinement_e1ae71d.WeightedRace
namespace WeightedCache3SUMRefinement_e1ae71d.WeightedRace
theorem _root_.solution : EndStatement.ThreeSum.SolvedInTime (384055881637/200000000000 : Rat) :=
  ThreeSum.optimized_solvedInTime_384055881637_200000000000
end WeightedCache3SUMRefinement_e1ae71d.WeightedRace
