-- Prove2me | Definitions.hex_a4.hex_7e.Def_Development_WeilBound_ThetaLifts_Reductions_ArchLie
-- name    : Development_WeilBound_ThetaLifts_Reductions_ArchLie
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:05.421713+00:00
-- url     : https://prove2.me/theorems/a47eb79a-7c7d-5518-aed4-6400ea12c843
-- title:
--   Arch Lie
-- statement:
--   Definitions and structural lemmas for Arch Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/ArchLie.lean

import Definitions.hex_7d.hex_e9.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ArchimedeanEvaluationVector
import Definitions.hex_78.hex_a5.Def_Development_WeilBound_ThetaLifts_Reductions_ExistsSmoothFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKR
open scoped TensorProduct NNReal ENNReal Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Real RealInnerProductSpace Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKF PositivityTheory.ThKF.W PositivityTheory.ThKF.A GlobalTheory.HeisSchA GlobalTheory.RealWeil
end PositivityTheory.ThKR


