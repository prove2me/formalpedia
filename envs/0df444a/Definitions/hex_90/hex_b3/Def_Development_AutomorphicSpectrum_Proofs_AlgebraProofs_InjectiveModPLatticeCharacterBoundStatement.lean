-- Prove2me | Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_InjectiveModPLatticeCharacterBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_InjectiveModPLatticeCharacterBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:37:08.691619+00:00
-- url     : https://prove2.me/theorems/90b30987-085b-54e9-9352-f2fa1fe5f238
-- title:
--   Injective Mod PLattice Character Bound Statement
-- statement:
--   Definitions and structural lemmas for Injective Mod PLattice Character Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/InjectiveModPLatticeCharacterBoundStatement.lean

import Mathlib
import Definitions.hex_70.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_InjectiveModPLatticeCharacterBound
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


