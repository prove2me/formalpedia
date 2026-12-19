-- Prove2me | Definitions.hex_64.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersectionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersectionStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:21:24.997582+00:00
-- url     : https://prove2.me/theorems/64112cbe-f530-55f0-a1cb-ed65bed34959
-- title:
--   Chart Bundle Extension Intersection Statement
-- statement:
--   Definitions and structural lemmas for Chart Bundle Extension Intersection Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartBundleExtensionIntersectionStatement.lean

import Mathlib
import Definitions.hex_91.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersection
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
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


