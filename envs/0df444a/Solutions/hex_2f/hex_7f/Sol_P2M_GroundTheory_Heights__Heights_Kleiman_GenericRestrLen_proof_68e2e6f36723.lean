-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_GenericRestrLen_proof_68e2e6f36723
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:38.659865+00:00
-- url     : https://prove2.me/submissions/f9443fbf-4fa0-4914-af62-d349070159b3

import Mathlib
import Definitions.hex_ec.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsGenericRestrLen
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
import Definitions.hex_19.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFiniteSections
import Definitions.hex_31.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PFibreSectionsFlat
import Definitions.hex_1c.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGenericRestrLen
import Theorems.hex_8e.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_length_spanQuot_toNat_c531729d4c3b
import Theorems.hex_40.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_idealSys_map_eq_extend_252923a3e4c9
import Theorems.hex_ce.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubSystem_extend_twist_7faed6abc2ed
import Theorems.hex_3b.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_span_secs_eq_secs_extend_88515a1497d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace GenericRestrLen
theorem _root_.solution : GenericRestrLen.Statement.{u, w} := by
  intro S _ _ F _ _ _ Ω _ _ _ _ N x Q qq hq
  unfold restrLen
  rw [idealSys_map_eq_extend x qq hq, ← SubSystem.extend_twist, ← span_secs_eq_secs_extend,
    ← span_secs_eq_secs_extend, length_spanQuot_toNat]
end GenericRestrLen
end GroundTheory.Heights₂.Heights.Kleiman
