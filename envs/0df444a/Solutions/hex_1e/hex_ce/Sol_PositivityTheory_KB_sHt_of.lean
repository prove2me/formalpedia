-- Prove2me | solution 1 for PositivityTheory.KB.sHt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:32.606133+00:00
-- url     : https://prove2.me/submissions/ef7a4959-958c-473d-934e-a715a5d790f3

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Definitions.hex_10.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_SHtOf
import Theorems.hex_cd.hex_e2.Thm_PositivityTheory_KB_HeightDistance_continuous_ht
import Theorems.hex_bc.hex_b4.Thm_PositivityTheory_KB_HeightDistance_ht_compact
import Theorems.hex_a2.hex_06.Thm_PositivityTheory_KB_HeightDistance_ht_emb
import Theorems.hex_23.hex_47.Thm_PositivityTheory_KB_HeightDistance_ht_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace PositivityTheory.KB
theorem _root_.solution : PositivityTheory.KB.SHt := by
  intro L _ _ hL N hN
  exact ⟨PositivityTheory.KB.HeightDistance.continuous_ht hN, PositivityTheory.KB.HeightDistance.ht_emb, PositivityTheory.KB.HeightDistance.ht_lower hN,
    PositivityTheory.KB.HeightDistance.ht_compact hN⟩
end PositivityTheory.KB
