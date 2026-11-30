-- Prove2me | solution 1 for Formalism.L2.Th1.GD.JL.hasSubst_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:33:45.880985+00:00
-- url     : https://prove2.me/submissions/ebe120d5-34c7-4d3d-b714-ec4066e19d1e

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open Formalism.L2.Th1.GD.JL
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.GD.JL
theorem _root_.solution {n B : Type} [Finite n] (k : B) :
    MvPowerSeries.HasSubst (fun i : n => (MvPowerSeries.X (k, i) : MvPowerSeries (B × n) K)) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _
end Formalism.L2.Th1.GD.JL
