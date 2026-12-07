-- Prove2me | solution 1 for GlobalTheory.ThK.SplitInv.rt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:01:03.304205+00:00
-- url     : https://prove2.me/submissions/79113ca5-9d10-4024-8aa6-c0be510fe53e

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
theorem _root_.solution {H : Type} [Group H] (k : H) {ι : Type} (s : Finset ι) (f : ι → H → ℂ) :
    rt k (∑ i ∈ s, f i) = ∑ i ∈ s, rt k (f i) :=
  map_sum (LinearMap.funLeft ℂ ℂ (fun g : H => g * k)) f s
end GlobalTheory.ThK.SplitInv
