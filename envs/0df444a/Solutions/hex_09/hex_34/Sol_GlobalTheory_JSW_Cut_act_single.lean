-- Prove2me | solution 1 for GlobalTheory.JSW.Cut.act_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:31:17.024141+00:00
-- url     : https://prove2.me/submissions/a1bf4c48-82f3-43da-b2f5-6de7450b8e77

import Mathlib
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {G : Type} [Monoid G]
namespace GlobalTheory.JSW.Cut
theorem _root_.solution (k : G) (c : ℂ) (f : G → ℂ) (g : G) :
    act (Finsupp.single k c) f g = c * f (g * k) :=
  Finsupp.sum_single_index (zero_mul _)
end GlobalTheory.JSW.Cut
