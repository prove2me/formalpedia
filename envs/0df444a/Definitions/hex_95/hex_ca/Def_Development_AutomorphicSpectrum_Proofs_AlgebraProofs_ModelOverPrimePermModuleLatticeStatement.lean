-- Prove2me | Definitions.hex_95.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLatticeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLatticeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T04:12:00.776203+00:00
-- url     : https://prove2.me/theorems/95ca4469-f926-5b27-ace6-ef3bdab5fd54
-- title:
--   Model Over Prime Perm Module Lattice Statement
-- statement:
--   Definitions and structural lemmas for Model Over Prime Perm Module Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverPrimePermModuleLatticeStatement.lean

import Mathlib
import Definitions.hex_fb.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLattice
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


