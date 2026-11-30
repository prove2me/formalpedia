-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GradFlag.A4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:00:44.956393+00:00
-- url     : https://prove2.me/submissions/5402a525-4ec2-4da5-852e-0332665ada1b

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_76.hex_81.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FlagFacts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GradFlag
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S
variable {n : ℕ} {ε : Fin n → Bool} {A : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.CompanionTheory.GradFlag
theorem _root_.solution (h : A * A * A = A) : A * A * A * A = A * A := by rw [h]
end GlobalTheory.CompanionTheory.GradFlag
