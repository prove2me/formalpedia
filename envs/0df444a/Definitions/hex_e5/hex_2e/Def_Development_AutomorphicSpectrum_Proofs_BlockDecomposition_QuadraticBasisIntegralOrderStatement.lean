-- Prove2me | Definitions.hex_e5.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrderStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrderStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T16:22:58.575389+00:00
-- url     : https://prove2.me/theorems/e52eb9ad-2797-512a-8967-afcfe221015d
-- title:
--   Quadratic Basis Integral Order Statement
-- statement:
--   Definitions and structural lemmas for Quadratic Basis Integral Order Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuadraticBasisIntegralOrderStatement.lean

import Mathlib
import Definitions.hex_1e.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralOrder
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass


