-- Prove2me | Definitions.hex_37.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveRatSectionSum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T23:01:00.070228+00:00
-- url     : https://prove2.me/theorems/375c00fc-80f0-5e95-b57b-1acaf5e05692
-- title:
--   PCurve Rat Section Sum
-- statement:
--   Definitions and structural lemmas for PCurve Rat Section Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveRatSectionSum.lean

import Mathlib
import Definitions.hex_d9.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveRatSectionSum
import Definitions.hex_f4.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveFormNonvanishing
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_b4.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PWWArithVar
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace CurveRationalSectionSum
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end CurveRationalSectionSum
end
end GroundTheory.Heights₂.Heights.Targets


