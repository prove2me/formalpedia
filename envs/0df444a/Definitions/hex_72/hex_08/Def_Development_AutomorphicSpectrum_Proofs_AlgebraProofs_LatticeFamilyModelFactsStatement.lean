-- Prove2me | Definitions.hex_72.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFactsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFactsStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:29:46.813505+00:00
-- url     : https://prove2.me/theorems/7208cd2d-3712-5a8a-93a5-2430fca5c503
-- title:
--   Lattice Family Model Facts Statement
-- statement:
--   Definitions and structural lemmas for Lattice Family Model Facts Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LatticeFamilyModelFactsStatement.lean

import Mathlib
import Definitions.hex_d7.hex_87.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelFacts
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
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
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)


