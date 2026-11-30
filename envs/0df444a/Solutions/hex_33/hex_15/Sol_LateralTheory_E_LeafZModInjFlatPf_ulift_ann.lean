-- Prove2me | solution 1 for LateralTheory.E.LeafZModInjFlatPf.ulift_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:57.220321+00:00
-- url     : https://prove2.me/submissions/b1be5530-4005-46c0-b20e-4c5bb354c4db

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_72.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafZModInjFlatPf
import Theorems.hex_a9.hex_11.Thm_LateralTheory_E_LeafZModInjFlatPf_zmod_ann

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafZModInjFlatPf
universe v
namespace LateralTheory.E.LeafZModInjFlatPf
theorem _root_.solution (q : ℕ) [NeZero q] :
    ∀ a : ULift.{1} (ZMod q), ∃ b, b * a = 0 ∧ ∀ r, r * b = 0 → ∃ s, r = s * a := by
  intro a
  obtain ⟨b, hba, hb⟩ := zmod_ann q a.down
  refine ⟨ULift.up b, ULift.ext _ _ hba, fun r hr => ?_⟩
  obtain ⟨s, hs⟩ := hb r.down (congrArg ULift.down hr)
  exact ⟨ULift.up s, ULift.ext _ _ hs⟩
end LateralTheory.E.LeafZModInjFlatPf
