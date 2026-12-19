-- Prove2me | Definitions.hex_91.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersection
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersection
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T04:19:55.798166+00:00
-- url     : https://prove2.me/theorems/91ce36a5-0499-5972-9817-e4e89c35fe45
-- title:
--   Chart Bundle Extension Intersection
-- statement:
--   Definitions and structural lemmas for Chart Bundle Extension Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartBundleExtensionIntersection.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_bf.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionComparisonStatement
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleIntersectionSymmetryStatement
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotAdd
end GlobalTheory.CompanionTheory.Ar.Num.QuotAdd


