-- Prove2me | solution 1 for ExpSchoolChoice.section_3_1_rm_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:36:21.02035+00:00
-- url     : https://prove2.me/submissions/7d2e6f99-598d-4dbf-8ad9-e29e3d1bd351

import Definitions.hex_2e.hex_0f.Def_ExpSchoolChoice_Mechanisms
import Definitions.hex_3a.hex_e0.Def_ExpSchoolChoice_Instances
open SchoolChoice.TTC ExpSchoolChoice
set_option maxRecDepth 8192
theorem solution :
    totalRank t2Pref t2MuEADA = 9 ∧
    (∃ ν : Fin 4 → Fin 4, IsMatching t2Cap ν ∧ totalRank t2Pref ν < totalRank t2Pref t2MuEADA) ∧
    t2MuRM ∈ rmSet t2Cap t2Pref ∧
    totalRank t2Pref t2MuRM = 7 ∧
    (fun i => rk (t2Pref i) (t2MuRM i)) = ![3, 1, 1, 2] := by
  simp only [rmSet, Set.mem_setOf_eq, IsParetoEfficient, IsRankEfficient, IsMatching, IsStable, Blocks]
  decide +kernel
