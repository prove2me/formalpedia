-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ModelChangeVeryAmple_proof_800590c90bcc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:15.181294+00:00
-- url     : https://prove2.me/submissions/e26cb4f3-ea5a-4acc-a06c-1ae19bbe43d6

import Mathlib
import Definitions.hex_7c.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherTer
import Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
import Definitions.hex_94.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtra
import Theorems.hex_6b.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_veryAmple_change_333820e8e236


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace ModelChangeVeryAmple
theorem _root_.solution (hGen : ModelChangeGen.Statement) : ModelChangeVeryAmple.Statement := by
  intro F _ Ω _ _ N K _ _ ι _ y k₀ e K' _ _ ι' _ y' k₀' e' hy hy' hx β β' hs
  exact veryAmple_change hGen F Ω N K ι y k₀ e K' ι' y' k₀' e' hy hy' hx β β' hs
end ModelChangeVeryAmple
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
