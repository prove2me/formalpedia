-- Prove2me | Definitions.hex_62.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenComplexPointsCoveringGenericDegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenComplexPointsCoveringGenericDegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:58.27614+00:00
-- url     : https://prove2.me/theorems/6238eef1-bd89-5af0-baf9-cc8674e915f2
-- title:
--   Exists Open Complex Points Covering Generic Degree
-- statement:
--   Definitions and structural lemmas for Exists Open Complex Points Covering Generic Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenComplexPointsCoveringGenericDegree.lean

import Mathlib
import Definitions.hex_8b.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DensConst
import Definitions.hex_72.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ContinuousBcPt
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_12.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSectionDivisorPullbackGeneric
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_66.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardComplexPointsFiniteEtaleFreeEqRank
import Definitions.hex_37.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardComplexPointFibreEqEncardRingHomExtensions
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtalePullbackCoordinatesGoodCover
import Definitions.hex_11.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtaleFiniteFreeNbhd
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
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Mix
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace GlobalTheory.CoverDegProj
end GlobalTheory.CoverDegProj


