-- Prove2me | Definitions.hex_53.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplit
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeEigenSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T04:25:29.124232+00:00
-- url     : https://prove2.me/theorems/5351a6ed-6ab8-51d6-9438-770e737c06ad
-- title:
--   Model Over Mod PLattice Eigen Split
-- statement:
--   Definitions and structural lemmas for Model Over Mod PLattice Eigen Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ModelOverModPLatticeEigenSplit.lean

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_3a.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementDStatement
import Definitions.hex_8c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamiliesGlueToBundleStatement
import Definitions.hex_89.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleProductStatement
import Definitions.hex_74.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyInjectiveModelFactsStatement
import Definitions.hex_03.hex_54.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeLieBundleIntersectionStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_80.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticeCharacterStatement
import Definitions.hex_f9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModelOverModPLatticePermutedStatement
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_InjectiveModPLatticeCharacterBoundStatement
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
namespace GlobalTheory.CompanionTheory.Ar.Num.GoodModel
end GlobalTheory.CompanionTheory.Ar.Num.GoodModel


