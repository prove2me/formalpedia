-- Prove2me | solution 1 for SameDiaZero.diamond_same_place_matchings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:43.925966+00:00
-- url     : https://prove2.me/submissions/645811c4-43fa-4e84-8d58-ebffd8122e7e

import Definitions.hex_23.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_DnDiaSame0FHolds
import Definitions.hex_b1.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_UpSame
import Definitions.hex_8e.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_EqualDiagonalEntriesAll
import Definitions.hex_80.hex_31.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiamondSamePlaceMatchings
import Theorems.hex_00.hex_df.Thm_SameDiaZero_dnDiaSame0F_holds
import Theorems.hex_c2.hex_47.Thm_SameDiaZero_eSame
import Theorems.hex_bc.hex_5d.Thm_SameDiaZero_upSame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SameDiaZero
namespace SameDiaZero
theorem _root_.solution : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.SameAll := by
  intro D u T
  refine ⟨?_, ?_, ?_⟩
  · apply upSame <;> assumption
  · apply dnDiaSame0F_holds <;> assumption
  · first
      | (apply eSame <;> assumption)
      | (apply e_main <;> assumption)
      | (apply eDiaSame0F <;> assumption)
end SameDiaZero
