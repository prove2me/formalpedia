-- Prove2me | Definitions.hex_ee.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFractionStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:56.482714+00:00
-- url     : https://prove2.me/theorems/ee531fa7-492a-5f57-bcf0-c20a82dcf17e
-- title:
--   Chart Rings Noetherian Fraction Statement
-- statement:
--   Definitions and structural lemmas for Chart Rings Noetherian Fraction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChartRingsNoetherianFractionStatement.lean

import Mathlib
import Definitions.hex_6f.hex_61.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartRingsNoetherianFraction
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


