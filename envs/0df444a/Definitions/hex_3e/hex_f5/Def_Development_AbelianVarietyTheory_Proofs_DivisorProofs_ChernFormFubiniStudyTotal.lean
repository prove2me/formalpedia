-- Prove2me | Definitions.hex_3e.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFubiniStudyTotal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFubiniStudyTotal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:22:32.957945+00:00
-- url     : https://prove2.me/theorems/3ef57afe-b675-58f3-bb48-0a6b124eae53
-- title:
--   Chern Form Fubini Study Total
-- statement:
--   Definitions and structural lemmas for Chern Form Fubini Study Total, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormFubiniStudyTotal.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_cc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjSpaceStandardChartFubiniStudyStatement
import Definitions.hex_fb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FubiniStudyHessianDeterminantRealPartStatement
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFubiniStudyDensityEqOneStatement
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
namespace GlobalTheory.FSMass
end GlobalTheory.FSMass


