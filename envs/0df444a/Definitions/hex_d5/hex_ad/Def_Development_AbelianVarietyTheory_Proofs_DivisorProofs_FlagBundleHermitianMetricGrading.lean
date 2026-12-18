-- Prove2me | Definitions.hex_d5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianMetricGrading
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianMetricGrading
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:52:08.572388+00:00
-- url     : https://prove2.me/theorems/d5adcbd5-4b3b-51e1-b2d6-53c1fc92d451
-- title:
--   Flag Bundle Hermitian Metric Grading
-- statement:
--   Definitions and structural lemmas for Flag Bundle Hermitian Metric Grading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleHermitianMetricGrading.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_60.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSuccessiveQuotientLineStatement
import Definitions.hex_cd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithVarietyRelativeDimDropStatement
import Definitions.hex_e0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricFlagSuccessiveQuotientExactStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricFlagQuotientConnectingMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
namespace GlobalTheory.SwapBundle
end GlobalTheory.SwapBundle


