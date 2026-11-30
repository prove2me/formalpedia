-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.ball_cpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:01:05.755637+00:00
-- url     : https://prove2.me/submissions/8f0e415b-041c-4da7-bf7f-f88821495bf4

import Definitions.hex_0e.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_ClosedEmb
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_84.hex_63.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SiegelSetsSL2AdelicTie
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_32.hex_8b.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_NonarchFiniteAdeleRing
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory Topology Filter Matrix NumberField IsDedekindDomain GroundTheory.Global
open scoped Pointwise MatrixGroups
variable (K : Type) [Field K] [NumberField K]
variable {K}
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution (r : ℝ) (C : Set (FiniteAdeleRing (𝓞 K) K)) (hC : IsCompact C) : IsCompact {x | ‖pI K x‖ ≤ r ∧ pF K x ∈ C} := by
  have : ∀ w : InfinitePlace K, ProperSpace w.Completion := fun w => ⟨fun x r => by
    rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).preimage_closedBall]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).isClosedEmbedding.isCompact_preimage (isCompact_closedBall _ _)⟩
  have := (isCompact_closedBall (0 : (w : InfinitePlace K) → w.Completion) r).prod hC
  exact (Set.ext fun x => and_congr_left' mem_closedBall_zero_iff :
    (Metric.closedBall (0 : (w : InfinitePlace K) → w.Completion) r ×ˢ C) = {x | ‖pI K x‖ ≤ r ∧ pF K x ∈ C}) ▸ this
end PositivityTheory.ThKEnd.Two
