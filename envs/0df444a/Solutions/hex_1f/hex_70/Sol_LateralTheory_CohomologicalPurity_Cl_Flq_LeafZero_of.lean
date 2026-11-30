-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.Flq.LeafZero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:56.591135+00:00
-- url     : https://prove2.me/submissions/96c25dae-303b-45f7-a36b-6ddb425f1046

import Definitions.hex_76.hex_c9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFlqPf
import Definitions.hex_c2.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafZeroPf
import Theorems.hex_b5.hex_07.Thm_LateralTheory_CohomologicalPurity_Cl_Flq_sec_eq_zero_of_isZero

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl LateralTheory.CohomologicalPurity.Cl.Flq
namespace LateralTheory.CohomologicalPurity.Cl.Flq
theorem _root_.solution : LeafZero := by
  intro R _ K X U n hz
  refine ⟨?_, ?_, ?_⟩
  · intro V W h a _
    rw [sec_eq_zero_of_isZero hz (rs h a)]
    exact zero_mem _
  · intro W a _
    rw [sec_eq_zero_of_isZero hz a]
    exact zero_mem _
  · intro V W h a _
    exact ⟨0, zero_mem _, (sec_eq_zero_of_isZero hz _).trans (sec_eq_zero_of_isZero hz a).symm⟩
end LateralTheory.CohomologicalPurity.Cl.Flq
