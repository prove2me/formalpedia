-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyMVPf.sch_pres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:40.207415+00:00
-- url     : https://prove2.me/submissions/8ac45146-2718-4324-9379-37d5c779e0d8

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyMVPf
namespace LateralTheory.CohomologicalPurity.Thom.HtpyMVPf
theorem _root_.solution : PreservesLimitsOfShape WalkingCospan sch := by
  unfold sch; infer_instance
end LateralTheory.CohomologicalPurity.Thom.HtpyMVPf
