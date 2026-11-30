-- Prove2me | solution 1 for GlobalTheory.CommDet.drop_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:10.073892+00:00
-- url     : https://prove2.me/submissions/82e10d6e-74cd-4fec-bc83-6c141cca010f

import Mathlib
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsStableGraphOfEqualAnnihilators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
open GlobalTheory GlobalTheory.CommDet
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type}
namespace GlobalTheory.CommDet
theorem _root_.solution (C : ι → Subalgebra ℂ (Module.End ℂ V)) (v : ι) {w : ι} (h : w ≠ v) :
    drop C v w = C w := by
  simp [drop, h]
end GlobalTheory.CommDet
