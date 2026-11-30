-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LRingPf.comm_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:47.041514+00:00
-- url     : https://prove2.me/submissions/10c1e75a-43f4-4973-8feb-613e20144b4c

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Theorems.hex_10.hex_72.Thm_LateralTheory_EtaleTrace_LRingPf_cast_cast
import Theorems.hex_9d.hex_88.Thm_LateralTheory_EtaleTrace_LRingPf_cast_usmul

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
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)
namespace LateralTheory.EtaleTrace.LRingPf
theorem _root_.solution (h6 : DivisorRingCompatibility) [NeZero q] (h' : m + n = r) (a : Ht q E n 0) (b : Ht q E m 0) :
    Ht.cast h (add_zero 0) (cup q a b) = ((n * m).negOnePow : ℤ) • Ht.cast h' (add_zero 0) (cup q b a) := by
  rw [(h6 q E).2.2 a b, cast_usmul, cast_cast, Units.smul_def]
end LateralTheory.EtaleTrace.LRingPf
