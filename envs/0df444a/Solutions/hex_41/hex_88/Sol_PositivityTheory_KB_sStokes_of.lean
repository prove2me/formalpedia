-- Prove2me | solution 1 for PositivityTheory.KB.sStokes_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:47:47.202878+00:00
-- url     : https://prove2.me/submissions/00cb51ea-c6d4-4aee-ab25-40f34e6dfc87

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_67.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_AlternatingMapSubBaseEqAlternatingSumRemoveNth
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq
import Definitions.hex_4c.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_PInsertNth
import Definitions.hex_b4.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SStokesOf
import Theorems.hex_0f.hex_65.Thm_PositivityTheory_KB_StokesSlices_asm
import Theorems.hex_e1.hex_d4.Thm_PositivityTheory_KB_StokesSlices_subAlt
import Theorems.hex_9b.hex_55.Thm_PositivityTheory_KB_StokesSlices_subHyp
import Theorems.hex_e2.hex_80.Thm_PositivityTheory_KB_StokesSlices_subSlice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : SStokes := by
  intro V _ _ U hU hUc q ω hω y hy
  exact StokesSlices.asm StokesSlices.subAlt StokesSlices.subHyp StokesSlices.subSlice U hU hUc q ω hω y hy
end PositivityTheory.KB
