-- Prove2me | solution 1 for GlobalTheory.T.ind_etale_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:53:59.517167+00:00
-- url     : https://prove2.me/submissions/03012a73-e41e-408c-ad82-db00ca37a12c

import Mathlib
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GroupActionHaarScalingContinuous
import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_28.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleModelOfIsColimit
import Definitions.hex_6e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOverEtaleOfIsIndEtale
import Definitions.hex_57.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleTensorProductLeft
import Definitions.hex_fb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIndEtaleAlgebraOfStrictlyHenselianEtaleStalkAf
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IndEtaleComp
import Theorems.hex_66.hex_14.Thm_GlobalTheory_IndEtaleComp_isIndEtale_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X Y Z : Type) [CommRing X] [CommRing Y] [CommRing Z] (f : X →+* Y) (g : Y →+* Z), GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale f → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale g → GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (g.comp f) := by
  first | (exact @GlobalTheory.IndEtaleComp.isIndEtale_comp) | (exact GlobalTheory.IndEtaleComp.isIndEtale_comp) | (intros; apply GlobalTheory.IndEtaleComp.isIndEtale_comp <;> assumption)
end _root_.GlobalTheory.T
