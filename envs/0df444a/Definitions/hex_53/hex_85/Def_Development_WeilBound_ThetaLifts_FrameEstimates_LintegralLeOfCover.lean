-- Prove2me | Definitions.hex_53.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LintegralLeOfCover
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_LintegralLeOfCover
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:10.548912+00:00
-- url     : https://prove2.me/theorems/5385f5ed-a067-5565-86cf-d7679b7874f1
-- title:
--   Lintegral Le Of Cover
-- statement:
--   Definitions and structural lemmas for Lintegral Le Of Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LintegralLeOfCover.lean

import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEst.Sieg
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
def shf (r : ℕ) (c : ℝ) : Fin r → ℝ := fun i => ((r : ℝ) - i.val) * |Real.log c|
end PositivityTheory.ThKEst.Sieg
end


