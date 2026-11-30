-- Prove2me | Definitions.hex_71.hex_52.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPairBaseExtensionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPairBaseExtensionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T10:10:01.826623+00:00
-- url     : https://prove2.me/theorems/71524077-b196-5e00-8330-da050ec17097
-- title:
--   Flag Pair Base Extension Statement
-- statement:
--   Definitions and structural lemmas for Flag Pair Base Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FlagPairBaseExtensionStatement.lean

import Mathlib
import Definitions.hex_32.hex_43.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPairBaseExtension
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


