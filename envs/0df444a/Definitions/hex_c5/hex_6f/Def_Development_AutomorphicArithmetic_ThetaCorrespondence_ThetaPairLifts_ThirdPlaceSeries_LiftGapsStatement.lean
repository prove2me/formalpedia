-- Prove2me | Definitions.hex_c5.hex_6f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftGapsStatement
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftGapsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T15:17:52.670754+00:00
-- url     : https://prove2.me/theorems/c56fc57d-ad68-544c-bee8-168682d9f3d8
-- title:
--   Lift Gaps Statement
-- statement:
--   Definitions and structural lemmas for Lift Gaps Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/LiftGapsStatement.lean

import Definitions.hex_ce.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAntitoneBoundaryStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftLambdaBound
import Definitions.hex_e2.hex_b2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LiftGaps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
end


