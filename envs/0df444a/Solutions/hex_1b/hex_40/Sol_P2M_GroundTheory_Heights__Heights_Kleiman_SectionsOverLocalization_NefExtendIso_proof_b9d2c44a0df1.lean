-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_proof_b9d2c44a0df1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:34:50.726389+00:00
-- url     : https://prove2.me/submissions/5d4b6e5c-3db7-4005-96a9-1d5c697bb781

import Mathlib
import Definitions.hex_fc.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_NefExtendIsoSt
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_72.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PNefExtendIso
import Theorems.hex_98.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_interNum_extend_41073bbcbd53
import Theorems.hex_98.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_NefExtendIso_isSubvar_comap_a7c2d693c28e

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
open MvPolynomial
noncomputable section
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace NefExtendIso
theorem _root_.solution : NefExtendIso.Statement := by
  intro S _ F _ _ Ω _ _ _ _ N x Q hφ hQ p' _ hp'
  rw [NefExtendIso.interNum_extend hφ Q p']
  exact hQ _ bot_le (NefExtendIso.isSubvar_comap hφ hp')
end NefExtendIso
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
