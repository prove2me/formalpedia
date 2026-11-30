-- Prove2me | Definitions.hex_ce.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumIntNumLClassListEqOfIsSymmetricStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumIntNumLClassListEqOfIsSymmetricStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:30:44.181818+00:00
-- url     : https://prove2.me/theorems/ce195ced-fa3d-5ce7-b0a4-5d4bffd6b2ab
-- title:
--   Sum Int Num LClass List Eq Of Is Symmetric Statement
-- statement:
--   Definitions and structural lemmas for Sum Int Num LClass List Eq Of Is Symmetric Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumIntNumLClassListEqOfIsSymmetricStatement.lean

import Mathlib
import Definitions.hex_54.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumIntNumLClassListEqOfIsSymmetric
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_98.hex_8d.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_TrivFlagKills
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


