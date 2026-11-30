-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LKunneth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:40:13.709543+00:00
-- url     : https://prove2.me/submissions/7a59774a-ce2b-4470-9bc6-bfde5912b535

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_fc.hex_c6.Def_Development_EtaleCohomology_EtaleTrace_LKunnethCut
import Theorems.hex_59.hex_9f.Thm_LateralTheory_EtaleTrace_kun_bijective_of_kunIso

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution (hR : LRing) (hK : LateralTheory.KummerTheory.GOAL) : LKunneth := by
  intro hB l _ k _ _ hl d e X Y p q hp hq n
  have hc := (hR hB l).1
  obtain ⟨⟨-, a2, -, -, -, a6n, a6r, -, -, a7, a8, a9, a10, a11⟩, ⟨b1, b2, b3, -, -⟩, -, ⟨-, e2, e3, e4, -, -⟩⟩ := hB
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, -⟩ := hq
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  exact kun_bijective_of_kunIso l p q n (hc _)
    (hK a2 a6n a6r a7 a8 a9 a10 a11 b1 b2 b3 e2 e3 e4 l k (isUnit_iff_ne_zero.2 hl) p q n 0)
end LateralTheory.EtaleTrace
