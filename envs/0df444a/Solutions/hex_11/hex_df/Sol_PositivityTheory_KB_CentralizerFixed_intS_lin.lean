-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.intS_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:43:01.165868+00:00
-- url     : https://prove2.me/submissions/021eb1d4-fda0-4ef1-bd4a-51ea3dd64f8f

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {q : ℕ} (ω : Form (HS L N) q) (A : HS L N →L[ℝ] HS L N) (Y : Fin (q + 1) → HS L N) :
    intS ω (fun j => A (Y j)) = intS (fun h => (ω (A h)).compContinuousLinearMap A) Y := by
  unfold intS
  congr 1
  ext t
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, map_add, map_sum, map_smul, map_sub,
    Function.comp_def]
end PositivityTheory.KB.CentralizerFixed
