-- Prove2me | Definitions.hex_b5.hex_58.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UniformizerModelPermModuleLattice
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UniformizerModelPermModuleLattice
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:01:02.890328+00:00
-- url     : https://prove2.me/theorems/b5589bb3-b9d4-517a-b9bf-c61b9c21ae63
-- title:
--   Uniformizer Model Perm Module Lattice
-- statement:
--   Definitions and structural lemmas for Uniformizer Model Perm Module Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UniformizerModelPermModuleLattice.lean

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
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
namespace GlobalTheory.CompanionTheory.CkRelations
noncomputable def allOne (q : ℕ) : Fin q →₀ ℕ := ∑ j, Finsupp.single j 1
end GlobalTheory.CompanionTheory.CkRelations


