-- Prove2me | solution 1 for P2M_GlobalTheory_ResGlue_red_sub__0516f57266d6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:13:52.967029+00:00
-- url     : https://prove2.me/submissions/c05af3e6-b015-497a-af7d-da82e75f6e92

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.ResGlue
variable {A : Type} [CommRing A]
namespace GlobalTheory.ResGlue
theorem _root_.solution {S : Subring A} {ϖ a b : A} (ha : a ∈ S) (hb : b ∈ S) :
    red S ϖ (a - b) = red S ϖ a - red S ϖ b := by
  rw [red_mem ha, red_mem hb, red_mem (sub_mem ha hb), ← map_sub]; rfl
end GlobalTheory.ResGlue
