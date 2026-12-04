-- Prove2me | Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ExistsColsDetNeZero
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_ExistsColsDetNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:44:12.863702+00:00
-- url     : https://prove2.me/theorems/4533c5eb-890d-5554-a9d0-149b6dcf45f5
-- title:
--   Exists Cols Det Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Cols Det Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/ExistsColsDetNeZero.lean

import Definitions.hex_9f.hex_ee.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IntMvPolynomialCoeffAbsSumMulLe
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end PositivityTheory.ThKEst
end


