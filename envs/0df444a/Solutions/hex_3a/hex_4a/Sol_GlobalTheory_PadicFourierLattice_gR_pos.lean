-- Prove2me | solution 1 for GlobalTheory.PadicFourierLattice.gR_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:23.265148+00:00
-- url     : https://prove2.me/submissions/c63856e1-906d-4547-a61b-959bda07d228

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
theorem _root_.solution : (0 : ℝ) < g := by exact_mod_cast hg.out.pos
end GlobalTheory.PadicFourierLattice
