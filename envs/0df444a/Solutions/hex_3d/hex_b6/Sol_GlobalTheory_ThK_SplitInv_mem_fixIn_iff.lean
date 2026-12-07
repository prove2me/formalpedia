-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.mem_fixIn_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:00:50.652526+00:00
-- url     : https://prove2.me/submissions/887bed17-5451-46b1-bac1-811461870e1d

import Mathlib
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_53.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdmissibleCompletelyReducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ThK.SplitInv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.SplitInv
namespace GlobalTheory.ThK.SplitInv
theorem _root_.solution {H : Type} [Group H] (S : Submodule ℂ (H → ℂ)) (K : Subgroup H) (φ : H → ℂ) :
    φ ∈ fixIn S K ↔ φ ∈ S ∧ ∀ k ∈ K, rt k φ = φ := Iff.rfl
end GlobalTheory.ThK.SplitInv
