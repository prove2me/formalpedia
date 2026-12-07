-- Prove2me | Definitions.hex_da.hex_41.Def_Development_AutomorphicArithmetic_AdelicQuotients_WeilRepresentationSmoothVectors
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_WeilRepresentationSmoothVectors
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:07.967426+00:00
-- url     : https://prove2.me/theorems/da41b5cf-4d9c-5aa9-a63a-10548aabb8c3
-- title:
--   Weil Representation Smooth Vectors
-- statement:
--   Definitions and structural lemmas for Weil Representation Smooth Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/WeilRepresentationSmoothVectors.lean

import Definitions.hex_16.hex_68.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SchurStep
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Definitions.hex_68.hex_80.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_UnipotentGroups_TendstoIndMul
import Definitions.hex_63.hex_76.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolFin
import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.PRep Formalism.BasicNotions
open UpperTheory.TP
section Left
open PositivityTheory.ThKEst PositivityTheory.ThKEst.levelStructure PositivityTheory.ThKEst.LatticeQuotientMeasure PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Left


