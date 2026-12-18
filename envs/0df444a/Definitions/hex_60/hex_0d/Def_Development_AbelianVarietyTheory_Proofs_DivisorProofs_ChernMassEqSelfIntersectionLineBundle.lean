-- Prove2me | Definitions.hex_60.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassEqSelfIntersectionLineBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassEqSelfIntersectionLineBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:25:39.391236+00:00
-- url     : https://prove2.me/theorems/600dfc7e-cda6-5e61-bd40-a6d127b77289
-- title:
--   Chern Mass Eq Self Intersection Line Bundle
-- statement:
--   Definitions and structural lemmas for Chern Mass Eq Self Intersection Line Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMassEqSelfIntersectionLineBundle.lean

import Mathlib
import Definitions.hex_f8.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialChernIntegralTensPowStatement
import Definitions.hex_cb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistAmpleGloballyGeneratedStatement
import Definitions.hex_11.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassEqSelfIntersectionOfGeneratedStatement
import Definitions.hex_38.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMultilinear
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ProjVar
set_option autoImplicit false
namespace GlobalTheory.MassDegree
end GlobalTheory.MassDegree


