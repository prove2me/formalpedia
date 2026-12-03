-- Prove2me | solution 1 for GlobalTheory.T.generic_degree_eq_geometric_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:21:57.416132+00:00
-- url     : https://prove2.me/submissions/cbb28268-fe94-47e0-9cdf-3180ca38d97b

import Mathlib
import Definitions.hex_2b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeEqGeometricDegree
import Mathlib
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_30.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenericDegreeEqGeometricDegreeStatement
import Theorems.hex_d3.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_genDegGeomDeg_of_system


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ArithIntersectionSystemStatement → ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement → GroundTheory.Heights₂.Heights.HilbertSamuel.GenDegGeomDeg.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Giv.genDegGeomDeg_of_system | exact GlobalTheory.CompanionTheory.Ar.Giv.genDegGeomDeg_of_system | (intros; apply GlobalTheory.CompanionTheory.Ar.Giv.genDegGeomDeg_of_system <;> assumption)
end _root_.GlobalTheory.T
