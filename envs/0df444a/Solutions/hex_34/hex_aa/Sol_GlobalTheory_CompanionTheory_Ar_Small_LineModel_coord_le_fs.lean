-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.LineModel.coord_le_fs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:53:17.348274+00:00
-- url     : https://prove2.me/submissions/96a07921-610e-420e-a999-ff50520b2ff2

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.LineModel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel
open ProjLine
namespace GlobalTheory.CompanionTheory.Ar.Small.LineModel
theorem _root_.solution (z : Ix (Fin 2) → ℂ) (p : Ix (Fin 2)) : ‖z p‖ ≤ fsLine1.h z :=
  PiLp.norm_apply_le (WithLp.toLp 2 z) p
end GlobalTheory.CompanionTheory.Ar.Small.LineModel
