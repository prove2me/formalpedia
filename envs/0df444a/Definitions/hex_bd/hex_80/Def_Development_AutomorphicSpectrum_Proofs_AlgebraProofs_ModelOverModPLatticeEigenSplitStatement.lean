-- Prove2me | Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplitStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplitStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:27:10.233459+00:00
-- url     : https://prove2.me/theorems/bd80bfa8-15be-567b-8470-b1bae0aa0f35
-- title:
--   Model Over Mod PLattice Eigen Split Statement
-- statement:
--   Definitions and structural lemmas for Model Over Mod PLattice Eigen Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeEigenSplitStatement.lean

import Mathlib
import Definitions.hex_53.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplit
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


