-- Prove2me | Definitions.hex_88.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomogeneousSwapRegular
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T01:43:24.691272+00:00
-- url     : https://prove2.me/theorems/88842648-fb2f-5324-acd1-2a1f0dcc53c0
-- title:
--   Exists Homogeneous Swap Regular
-- statement:
--   Definitions and structural lemmas for Exists Homogeneous Swap Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHomogeneousSwapRegular.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_3d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSumSwap
import Definitions.hex_12.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoEmbeddingsOfTranscendental
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExists
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankTwoGradedDeterminantIsometricStatement
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularBaseRankTwoMetricFamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open GlobalTheory.Cartier
open scoped Classical
namespace GlobalTheory.CovTest.SwapLine
end GlobalTheory.CovTest.SwapLine
end


