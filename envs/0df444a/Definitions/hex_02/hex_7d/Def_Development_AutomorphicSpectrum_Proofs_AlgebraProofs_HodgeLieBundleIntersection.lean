-- Prove2me | Definitions.hex_02.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLieBundleIntersection
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLieBundleIntersection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T04:23:05.767977+00:00
-- url     : https://prove2.me/theorems/027da9cb-b0e7-56cb-95ec-9da2caf0a577
-- title:
--   Hodge Lie Bundle Intersection
-- statement:
--   Definitions and structural lemmas for Hodge Lie Bundle Intersection, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeLieBundleIntersection.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_69.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementAStatement
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_64.hex_11.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleExtensionIntersectionStatement
import Definitions.hex_99.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquivStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Num.HodgeTate
end GlobalTheory.CompanionTheory.Ar.Num.HodgeTate


