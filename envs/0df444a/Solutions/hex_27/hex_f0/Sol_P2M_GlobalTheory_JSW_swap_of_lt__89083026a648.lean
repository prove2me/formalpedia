-- Prove2me | solution 1 for P2M_GlobalTheory_JSW_swap_of_lt__89083026a648
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:30:19.768357+00:00
-- url     : https://prove2.me/submissions/1e75d0e4-2750-4315-bfa4-64e939ceefb5

import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}
open scoped Matrix
namespace GlobalTheory.JSW
theorem _root_.solution {ρ j i : Fin n} (hj : j ≤ ρ) (hi : ρ < i) : Equiv.swap j ρ i = i :=
  Equiv.swap_apply_of_ne_of_ne (lt_of_le_of_lt hj hi).ne' hi.ne'
end GlobalTheory.JSW
