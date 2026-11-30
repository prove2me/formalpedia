-- Prove2me | solution 1 for PositivityTheory.KB.TwSMInt2.sIntB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:33.503468+00:00
-- url     : https://prove2.me/submissions/8b6e2dd0-9bad-4404-89fb-a849bb8c185f

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_5e.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_SetLIntegralLeOfMul
import Definitions.hex_be.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_MtInvUpper
import Definitions.hex_68.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_SIntB
import Theorems.hex_35.hex_01.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_cpt_Om
import Theorems.hex_fd.hex_8b.Thm_PositivityTheory_KB_TwSMInt2_main_of_pack
import Theorems.hex_11.hex_9c.Thm_PositivityTheory_KB_TwSMInt2_pack


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2
namespace PositivityTheory.KB.TwSMInt2
theorem _root_.solution : PositivityTheory.KB.SIntB := by
  intro L _ _ _ N hN μ _ M T B hB C hC f hf
  exact main_of_pack (ι := InfinitePlace L) hN μ (MomentRationality.Cz.Pk.cpt_Om M) T B
    (pack μ (MomentRationality.Cz.Pk.cpt_Om M) M T fun p hp w => ⟨hp.1 w, hp.2.1 w⟩) hB C hC f hf
end PositivityTheory.KB.TwSMInt2
