-- Prove2me | Definitions.hex_fb.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLattice
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverPrimePermModuleLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T04:11:04.276048+00:00
-- url     : https://prove2.me/theorems/fb9bb3f7-099e-5d11-b79f-b5f01d8253cf
-- title:
--   Model Over Prime Perm Module Lattice
-- statement:
--   Definitions and structural lemmas for Model Over Prime Perm Module Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverPrimePermModuleLattice.lean

import Mathlib
import Definitions.hex_3d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtensionStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Num.BiratJoin
end GlobalTheory.CompanionTheory.Ar.Num.BiratJoin


