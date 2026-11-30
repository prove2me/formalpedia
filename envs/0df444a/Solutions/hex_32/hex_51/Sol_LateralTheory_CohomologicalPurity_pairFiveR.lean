-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pairFiveR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:14.206325+00:00
-- url     : https://prove2.me/submissions/6607176c-b133-4f8a-b54a-e1b41bf5ef87

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
import Theorems.hex_af.hex_92.Thm_LateralTheory_CohomologicalPurity_pairFiveR_surj
import Theorems.hex_fd.hex_c3.Thm_LateralTheory_CohomologicalPurity_pairFiveR_inj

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : PairFiveR := by
  intro bd q J _ _ F P c hc hm hP i hL hS n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  exact ⟨pairFiveR_surj bd q F P c hc hm hP i _ (hL _) hS,
    fun j y hy => pairFiveR_inj bd q F P c hc hm hP i hL hS m j y hy⟩
end LateralTheory.CohomologicalPurity
