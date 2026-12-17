-- Prove2me | Definitions.hex_0e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMassPullMulDegreeField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:16:13.598481+00:00
-- url     : https://prove2.me/theorems/0e92b50b-7f46-5e11-b0eb-d687d2c057c4
-- title:
--   Chern Mass Pull Mul Degree Field
-- statement:
--   Definitions and structural lemmas for Chern Mass Pull Mul Degree Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMassPullMulDegreeField.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_01.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCoveringChartsGenericallyFiniteFieldStatement
import Definitions.hex_9a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMeasurePartPreimageCoveringFieldStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartComplementDenseOpenNullFieldStatement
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
namespace GlobalTheory.ChernMassPull
end GlobalTheory.ChernMassPull


