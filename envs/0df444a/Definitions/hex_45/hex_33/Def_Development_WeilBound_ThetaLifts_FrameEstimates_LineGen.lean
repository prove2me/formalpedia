-- Prove2me | Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineGen
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_LineGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:40:49.796315+00:00
-- url     : https://prove2.me/theorems/45337794-f83a-5156-b80c-735ced1cdd90
-- title:
--   Line Gen
-- statement:
--   Definitions and structural lemmas for Line Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/LineGen.lean

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace ExponentialLineGeneration
set_option linter.unusedSectionVars false
section Banach
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
end Banach
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end ExponentialLineGeneration
end PositivityTheory.ThKEst
end


