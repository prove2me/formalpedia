-- Prove2me | solution 1 for SPGT.crst_14_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:57:42.632477+00:00
-- url     : https://prove2.me/submissions/97d7c340-b6a1-4cf5-ae80-2ee5f6dd2610

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Theorems.hex_dd.hex_e0.Thm_SPGT_S14_cube_of_double_diamond
import Theorems.hex_55.hex_2e.Thm_SPGT_S14_maximal_cube_decomposition

open StrongPerfectGraph.Main SPGT

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F5 G) (hD : ContainsDoubleDiamond G) :
    IsProperTwoJoin G ∨ IsProperTwoJoin Gᶜ ∨ AdmitsBalancedSkewPartition G := by
  obtain ⟨A, B, C, D, hK⟩ := SPGT.S14.cube_of_double_diamond G hD
  exact SPGT.S14.maximal_cube_decomposition G hG A B C D hK
