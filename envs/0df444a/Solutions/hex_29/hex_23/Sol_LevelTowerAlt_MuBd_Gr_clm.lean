-- Prove2me | solution 1 for LevelTowerAlt.MuBd.Gr.clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:07:31.434124+00:00
-- url     : https://prove2.me/submissions/1a6ad82a-093b-4ad2-a200-4fdc8d731815

import Mathlib
import Definitions.hex_6e.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGramDetSandwich
import Definitions.hex_15.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LoewnerDetBound
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_f3.hex_ff.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_SubmatrixGram

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Asymptotics
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements
open scoped ComplexOrder
open LevelTowerAlt LevelTowerAlt.MuBd
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {l : Filter V} {L E : V → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
namespace LevelTowerAlt.MuBd
namespace Gr
theorem _root_.solution {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G) {f : V → F}
    (hf : Gr l L E f) : Gr l L E fun t => T (f t) := by
  refine ⟨hf.diff.mono fun t h => T.differentiableAt.comp t h, (T.isBigO_comp f l).trans hf.bdd, ?_⟩
  refine (((ContinuousLinearMap.compL ℝ V F G T).isBigO_comp (fderiv ℝ f) l).trans hf.der).congr' ?_
    EventuallyEq.rfl
  filter_upwards [hf.diff] with t h
  exact ((T.hasFDerivAt.comp t h.hasFDerivAt).fderiv).symm
end Gr
end LevelTowerAlt.MuBd
