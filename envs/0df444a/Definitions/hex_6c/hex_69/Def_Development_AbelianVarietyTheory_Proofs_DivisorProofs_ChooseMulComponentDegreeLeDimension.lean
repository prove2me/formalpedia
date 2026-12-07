-- Prove2me | Definitions.hex_6c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulComponentDegreeLeDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChooseMulComponentDegreeLeDimension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:10:01.097798+00:00
-- url     : https://prove2.me/theorems/6c692751-25de-58e0-bf50-9a90521824b5
-- title:
--   Choose Mul Component Degree Le Dimension
-- statement:
--   Definitions and structural lemmas for Choose Mul Component Degree Le Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChooseMulComponentDegreeLeDimension.lean

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_f6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AsIdealSpMapClosedPoint
import Definitions.hex_62.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelRankDegreeShareLeStatement
import Definitions.hex_f7.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageDegEqDel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open Formalism.L2.Pj Formalism.NormVectorIdentities.Items
set_option autoImplicit false
namespace GlobalTheory.HSCore.CompShare
end GlobalTheory.HSCore.CompShare


