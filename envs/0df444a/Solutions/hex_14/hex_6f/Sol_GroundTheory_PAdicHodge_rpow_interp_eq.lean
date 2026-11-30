-- Prove2me | solution 1 for GroundTheory.PAdicHodge.rpow_interp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:56:41.905746+00:00
-- url     : https://prove2.me/submissions/f9278ed6-806a-4c74-a71d-11a082233273

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
namespace GroundTheory.PAdicHodge
theorem _root_.solution {a b t c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a ^ (1 - t) * b ^ t) ^ c = (a ^ c) ^ (1 - t) * (b ^ c) ^ t := by
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _), ← Real.rpow_mul ha,
    ← Real.rpow_mul hb, ← Real.rpow_mul ha, ← Real.rpow_mul hb, mul_comm (1 - t), mul_comm t]
end GroundTheory.PAdicHodge
