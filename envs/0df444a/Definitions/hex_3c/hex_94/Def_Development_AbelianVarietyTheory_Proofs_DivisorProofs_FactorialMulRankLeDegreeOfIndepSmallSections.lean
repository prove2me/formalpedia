-- Prove2me | Definitions.hex_3c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulRankLeDegreeOfIndepSmallSections
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorialMulRankLeDegreeOfIndepSmallSections
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:46:45.444533+00:00
-- url     : https://prove2.me/theorems/3c9416dc-540a-52ae-aae5-9cf4c9cc9ab8
-- title:
--   Factorial Mul Rank Le Degree Of Indep Small Sections
-- statement:
--   Definitions and structural lemmas for Factorial Mul Rank Le Degree Of Indep Small Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorialMulRankLeDegreeOfIndepSmallSections.lean

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_b3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFiniteStatement
import Definitions.hex_d1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleArithHilbertSamuelLargeRadiusPairStatement
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependentStatement
import Definitions.hex_00.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankLeOfGrowthInRadiusStatement
import Definitions.hex_67.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBalls
import Definitions.hex_f5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBallFamMonoNegAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef


