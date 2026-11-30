-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.HilbertPairing.three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:04:14.232284+00:00
-- url     : https://prove2.me/submissions/7720cea8-b979-485d-aea8-86ba8866d8b6

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_97.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_ClosureBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.HilbertPairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace PositivityTheory.KB.SpectralGap.HilbertPairing
theorem _root_.solution (u₁ u₂ u₃ : H) : ‖u₁ + u₂ + u₃‖ ^ 2 =
    ‖u₁ + u₂‖ ^ 2 + ‖u₃ + u₁‖ ^ 2 + ‖u₃ + u₂‖ ^ 2 - (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) := by
  simp only [norm_add_sq_real, inner_add_left]
  rw [real_inner_comm u₃ u₁, real_inner_comm u₃ u₂]
  ring
end PositivityTheory.KB.SpectralGap.HilbertPairing
