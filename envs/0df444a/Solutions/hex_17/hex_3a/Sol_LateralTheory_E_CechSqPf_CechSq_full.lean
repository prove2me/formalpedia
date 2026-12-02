-- Prove2me | solution 1 for LateralTheory.E.CechSqPf.CechSq_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T15:30:08.641053+00:00
-- url     : https://prove2.me/submissions/6c401738-40dc-413c-960d-c4bbf528abe9

import Definitions.hex_b1.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_CechSqPf
import Definitions.hex_40.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_IntegralSurjectiveRingCechAugmentationEtaleEqv
import Theorems.hex_a8.hex_2b.Thm_LateralTheory_E_CechSqPf_Level0_of
import Theorems.hex_c0.hex_ef.Thm_LateralTheory_E_CechSqPf_LevelPush_of
import Theorems.hex_9a.hex_b4.Thm_LateralTheory_E_CechSqPf_integral_surjective_ring_cech_augmentation_etale_eqv
import Theorems.hex_87.hex_b7.Thm_LateralTheory_E_CechSqPf_BaseChange_of
import Theorems.hex_d8.hex_32.Thm_LateralTheory_E_CechSqPf_cechConerve_levelwise
import Theorems.hex_53.hex_e2.Thm_LateralTheory_E_CechSqPf_CechSq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescIntPf LateralTheory.E.CechSqPf
open LateralTheory LateralTheory.E LateralTheory.E.CechSqPf
namespace LateralTheory.E.CechSqPf
theorem _root_.solution : CechSq :=
  CechSq_of integral_surjective_ring_cech_augmentation_etale_eqv BaseChange_of LevelPush_of cechConerve_levelwise (Level0_of LevelPush_of)
end LateralTheory.E.CechSqPf
