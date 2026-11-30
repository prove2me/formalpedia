-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.PGap.linv_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:59:42.407558+00:00
-- url     : https://prove2.me/submissions/cfe302a1-bbc0-4c04-ae5b-d8e4373ee294

import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_24.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGapAvg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.PGap
variable {Λ S : Type} [Group Λ] [Group S] (j : Λ →* S)
namespace PositivityTheory.KB.SpectralGap.PGap
theorem _root_.solution {E E' : Subgroup Λ} (h : E ≤ E') {u : S → ℝ} (hu : LInv j E' u) : LInv j E u :=
  fun γ hγ x => hu γ (h hγ) x
end PositivityTheory.KB.SpectralGap.PGap
