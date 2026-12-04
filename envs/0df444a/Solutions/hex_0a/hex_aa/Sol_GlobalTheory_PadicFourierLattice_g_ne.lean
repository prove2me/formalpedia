-- Prove2me | solution 1 for GlobalTheory.PadicFourierLattice.g_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:03.293212+00:00
-- url     : https://prove2.me/submissions/f9013723-0e82-42fd-8f0f-9c54f0c0d490

import Mathlib
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_90.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousOfInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PadicFourierLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
variable {g : ℕ} [hg : Fact g.Prime] {n : ℕ}
namespace GlobalTheory.PadicFourierLattice
theorem _root_.solution : (g : ℚ_[g]) ≠ 0 := by exact_mod_cast hg.out.ne_zero
end GlobalTheory.PadicFourierLattice
