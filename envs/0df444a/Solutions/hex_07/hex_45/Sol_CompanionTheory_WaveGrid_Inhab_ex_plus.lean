-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Inhab.ex_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:38:45.98353+00:00
-- url     : https://prove2.me/submissions/9385f115-0667-4416-b034-a176747d3ca5

import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_fd.hex_42.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CfgTie
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Theorems.hex_47.hex_66.Thm_CompanionTheory_WaveGrid_Inhab_nq_plus
import Theorems.hex_87.hex_20.Thm_CompanionTheory_WaveGrid_Inhab_hypLamX
import Theorems.hex_e4.hex_32.Thm_CompanionTheory_WaveGrid_Inhab_hypTypeX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Inhab
open Formalism.FourierDecayAlt Finset CompanionTheory.WaveGrid GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid.Inhab
theorem _root_.solution : NQ ⟨3, 0, 1, 1, uX, uP uX 1 36⟩ (PStar (lamX 20) 10) {-3, -20, -21, -34}
    (nqΛ ⟨3, 0, 1, 1, uX, uP uX 1 36⟩ 80) := by
  refine nq_plus 3 0 1 1 one_pos one_pos (lamX 20) uX 10 20 80 (hypLamX 20 (by norm_num) (by norm_num))
    (hypTypeX 20 (by norm_num) (by norm_num)) 1 36 le_rfl (by norm_num) (by norm_num [uX]) _ ?_
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> norm_num [uX]
end CompanionTheory.WaveGrid.Inhab
