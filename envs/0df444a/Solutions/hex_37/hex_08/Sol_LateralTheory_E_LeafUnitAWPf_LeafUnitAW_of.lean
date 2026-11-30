-- Prove2me | solution 1 for LateralTheory.E.LeafUnitAWPf.LeafUnitAW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:59:45.380138+00:00
-- url     : https://prove2.me/submissions/8c08e01f-4b9e-44e5-8b46-3c9aa1e34377

import Definitions.hex_08.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRingUnitPf
import Definitions.hex_82.hex_d6.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitAWPf
import Theorems.hex_a0.hex_06.Thm_LateralTheory_E_LeafUnitAWPf_main_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafUnitAWPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafRingUnitPf
namespace LateralTheory.E.LeafUnitAWPf
theorem _root_.solution : LeafUnitAW := by
  intro q _ E i μ hU α hα n β
  exact main_gen q E i (0 + i) (by ring) μ hU α hα n (0 + n) (by ring) β
end LateralTheory.E.LeafUnitAWPf
