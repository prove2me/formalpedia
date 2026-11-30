-- Prove2me | solution 1 for Formalism.DimensionVariation.liftOperatorBound
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:35:18.927242+00:00
-- url     : https://prove2.me/submissions/581a6645-9c08-4953-939b-10f785a89c71

import Definitions.hex_bd.hex_31.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_Assembly
import Definitions.hex_23.hex_d8.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_HeightsoundOf
import Definitions.hex_35.hex_ee.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_BlockIntegralOf
import Definitions.hex_5d.hex_8a.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_ClassSchur
import Mathlib
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_8f.hex_ff.Def_Formalism_ThetaSupremumBounds_StatementD
import Definitions.hex_48.hex_d3.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_DominanceMono
import Definitions.hex_ce.hex_c1.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_FockJet
import Definitions.hex_db.hex_2e.Def_Formalism_ThetaSupremumBounds_GaussianShiftBounds_GaussCoord
import Definitions.hex_49.hex_70.Def_Formalism_ThetaSupremumBounds_StatementE
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Theorems.hex_19.hex_69.Thm_Formalism_DimensionVariation_liftOperatorBound_of_fockJet
import Theorems.hex_a5.hex_31.Thm_Formalism_DimensionVariation_gaussianCoeffIntegral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.DimensionVariation
namespace Formalism.DimensionVariation
theorem _root_.solution : LiftOperatorBound := liftOperatorBound_of_fockJet gaussianCoeffIntegral
end Formalism.DimensionVariation
