-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.avg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:12.997832+00:00
-- url     : https://prove2.me/submissions/f9415537-6284-45e9-92b3-8bf0c9c54a7f

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution {R : ℝ} (hR : R ≠ 0) : avg R 0 = 1 := by
  simp [avg, hR]
end GlobalTheory.ExpSumUniq
