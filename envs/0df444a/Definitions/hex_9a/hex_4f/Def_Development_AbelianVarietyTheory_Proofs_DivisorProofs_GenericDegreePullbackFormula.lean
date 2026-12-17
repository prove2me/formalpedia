-- Prove2me | Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:08:56.743277+00:00
-- url     : https://prove2.me/theorems/9a4f488f-49c9-5099-a23f-d0c0e9656945
-- title:
--   Generic Degree Pullback Formula
-- statement:
--   Definitions and structural lemmas for Generic Degree Pullback Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericDegreePullbackFormula.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZeroStatement
import Definitions.hex_fe.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenEtaleChartCoveringComplexPointsStatement
import Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensityPullbackWeightInLiftedChartStatement
import Definitions.hex_b0.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartPreimageOfFiniteLiftedChartCoveringStatement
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
open MeasureTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.Points
open scoped ENNReal
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.GdegPullProof
end GlobalTheory.GdegPullProof
namespace GlobalTheory.CovTest
end GlobalTheory.CovTest
end


