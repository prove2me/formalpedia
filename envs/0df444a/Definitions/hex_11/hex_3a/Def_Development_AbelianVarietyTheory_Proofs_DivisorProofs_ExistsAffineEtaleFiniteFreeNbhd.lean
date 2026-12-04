-- Prove2me | Definitions.hex_11.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T19:18:39.950506+00:00
-- url     : https://prove2.me/theorems/113acc7d-b2b9-566f-ae9a-ed8b3bac791c
-- title:
--   Exists Affine Etale Finite Free Nbhd
-- statement:
--   Definitions and structural lemmas for Exists Affine Etale Finite Free Nbhd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineEtaleFiniteFreeNbhd.lean

import Mathlib
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_6d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAwayOfIsAlgebraicOfFiniteType
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeAwayMulOfFiniteType
import Definitions.hex_83.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleAwayOfIsAlgebraic
import Definitions.hex_3a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageEqOfFiniteAppLE
import Definitions.hex_04.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppLEInjectiveOfGenericPointMap
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicAppLE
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
namespace GlobalTheory.GenFinEtField
end GlobalTheory.GenFinEtField


